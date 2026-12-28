/* HW4. Промежуточное представление и базовые оптимизации (на front-end из HW3).
   База — весь код HW3 (лексер на dfa.h, LL(1)-парсер, проверка типов, аннотированный AST);
   чтобы не дублировать ~1250 строк, hw03.c включается целиком, его main переименован. */
#define main hw03_main
#include "../HW03/hw03.c"
#undef main
#include <stdint.h>

#define MAXV 256 /* число переменных одной функции (вершины графа конфликтов) */
#define NAMSZ 128 /* буфер для текста одного операнда */

/* ===================== Пункт 1. IR: формат =====================
   Инструкции (L — метка, x, y, z — переменные или константы):
     L: | x := y | x := y op z | x := op y | x := load a[i] | x := update(a, i, y)
     | if x goto L | goto L | x1, …, xm := call f(y1, …, yn) | return x1, …, xm
   op: + - * / < <= > >= == != и унарные - length. */

/* Операнд: номер переменной (>= 0) либо константа (< 0: -1 - номер в таблице kons). */
static int kons[4096], nkonst; /* значения констант (без повторов) */

enum { I_NONE, I_LAB, I_COPY, I_BIN, I_UN, I_LOAD, I_UPD, I_IF, I_GOTO, I_CALL, I_RET };

/* Инструкция: вид; lab — метка; dst — результат; op — операция; a, b, c — операнды
   (update: массив, индекс, значение); fn — вызываемая функция;
   list — m результатов и n аргументов вызова (n — поле b) либо операнды return. */
typedef struct { int kind, lab, dst, a, b, c, n, *list; const char *op, *fn; } Ins;
static Ins ins[1 << 16];
static int nins, opspool[1 << 16], nopool; /* инструкции и пул их списков */

/* Функция в IR: объявление в AST, число параметров и возвратов, диапазон инструкций, переменные
   (имена по номерам); va[v] — переменная v имеет тип int[]; nv0, nc0 — число вершин графа
   конфликтов и цветов до оптимизаций. */
typedef struct { Node *decl; int npar, nret, ib, ie, nv, nv0, nc0; bool va[MAXV]; const char *vn[MAXV]; } IFn;
static IFn fns[64];
static char vpool[1 << 16];    /* пул имен переменных IR */
static size_t vsp;
static int nfn, cf;            /* cf — текущая функция (генерация, анализ, печать) */
static int labpos[64][1024];     /* labpos[f][L] — индекс инструкции «L:» */
static int nlab, ntmp;          /* счётчики меток и временных текущей функции */

static jmp_buf runerr;          /* точка возврата при ошибке выполнения */
static char runmsg[64];         /* сообщение об ошибке выполнения */

/* Ошибка выполнения: деление на ноль, выход за границы массива, … */
static void fail(const char *msg) { strcpy(runmsg, msg); longjmp(runerr, 1); }

/* Выход при превышении лимитов представления (как в базе HW3). */
static void bail(void) { fprintf(out, "программа слишком велика\n"); exit(1); }

/* Бинарная операция над int: переполнение — по модулю 2^32 (не ошибка, в том числе INT_MIN / -1);
   деление на 0 — ошибка выполнения. */
static int32_t calc(const char *op, int32_t a, int32_t b) {
    uint32_t x = a, y = b;
    switch (op[0]) {
    case '+': return x + y;
    case '-': return x - y;
    case '*': return x * y;
    case '/':
        if (!b) fail("деление на ноль");
        return a == INT32_MIN && b == -1 ? a : a / b;
    case '<': return op[1] ? a <= b : a < b;
    case '>': return op[1] ? a >= b : a > b;
    case '=': return a == b;
    default:  return a != b;
    }
}

/* Операнд-константа со значением c. */
static int konst(int c) {
    for (int k = 0; k < nkonst; k++)
        if (kons[k] == c) return -1 - k;
    if (nkonst == (int)(sizeof kons / sizeof *kons)) bail();
    kons[nkonst] = c;
    return -1 - nkonst++;
}

/* Поиск переменной текущей функции по имени или -1. */
static int lookup(const char *name) {
    for (int v = 0; v < fns[cf].nv; v++)
        if (!strcmp(fns[cf].vn[v], name)) return v;
    return -1;
}

/* Номер переменной по имени; добавляет в таблицу текущей функции (имя копируется в пул vpool), если его еще нет. */
static int var(const char *name) {
    int v = lookup(name);
    if (v < 0) {
        if (fns[cf].nv == MAXV || vsp + strlen(name) + 1 > sizeof vpool) bail();
        fns[cf].vn[v = fns[cf].nv++] = strcpy(vpool + vsp, name);
        vsp += strlen(name) + 1;
    }
    return v;
}

/* Новая временная t1, t2, … (номер пропускается, если такое имя уже есть в функции). */
static int newtmp(void) {
    char name[16];
    do sprintf(name, "t%d", ++ntmp);
    while (lookup(name) >= 0);
    return var(name);
}

/* Имя операнда: константа — числом, переменная — именем; результат в buf. */
static const char *oname(int v, char *buf) {
    if (v < 0) snprintf(buf, NAMSZ, "%d", kons[-1 - v]);
    else snprintf(buf, NAMSZ, "%s", fns[cf].vn[v]);
    return buf;
}

/* Список операндов через запятую («x, 1»); результат в buf. */
static const char *names(const int *v, int n, char *buf) {
    char one[NAMSZ];
    buf[0] = 0;
    for (int k = 0; k < n; k++) {
        if (k) strcat(buf, ", ");
        strcat(buf, oname(v[k], one));
    }
    return buf;
}

/* Текст инструкции в формате IR; результат в buf. */
static char *itxt(int i, char *buf) {
    Ins *p = &ins[i];
    char a[NAMSZ], b[NAMSZ], c[NAMSZ], ls[1024], la[1024];
    const char *d = fns[cf].vn[p->dst];
    switch (p->kind) {
    case I_LAB:  sprintf(buf, "L%d:", p->lab); break;
    case I_COPY: sprintf(buf, "%s := %s", d, oname(p->a, a)); break;
    case I_BIN:  sprintf(buf, "%s := %s %s %s", d, oname(p->a, a), p->op, oname(p->b, b)); break;
    case I_UN:   sprintf(buf, "%s := %s %s", d, p->op, oname(p->a, a)); break;
    case I_LOAD: sprintf(buf, "%s := load %s[%s]", d, oname(p->a, a), oname(p->b, b)); break;
    case I_UPD:  sprintf(buf, "%s := update(%s, %s, %s)", d, oname(p->a, a), oname(p->b, b), oname(p->c, c)); break;
    case I_IF:   sprintf(buf, "if %s goto L%d", oname(p->a, a), p->lab); break;
    case I_GOTO: sprintf(buf, "goto L%d", p->lab); break;
    case I_CALL: sprintf(buf, "%s := call %s(%s)", names(p->list, p->n, ls), p->fn, names(p->list + p->n, p->b, la)); break;
    case I_RET:  sprintf(buf, "return %s", names(p->list, p->n, ls)); break;
    default:     strcpy(buf, "");
    }
    return buf;
}

/* ===================== Пункт 1. Генерация IR из аннотированного AST ===================== */

static void gen_cond(Node *e, int lt, int lf), gen_stmt(Node *s);
static void (*gen_check)(Node *stmt); /* проект: порождение кода проверок assert/assume во время выполнения (0 — выключено) */

/* Инструкция-метка «L:»; запоминает позицию для переходов. */
static void gen_lab(int l) { labpos[cf][l] = nins; ins[nins++] = (Ins){.kind = I_LAB, .lab = l}; }

/* Номер новой метки текущей функции. */
static int newlab(void) {
    if (nlab == (int)(sizeof labpos[0] / sizeof labpos[0][0])) bail();
    return ++nlab;
}

/* Выражение → операнд: литерал и переменная дают себя; операция записывает результат прямо в dst
   (dst < 0 — новая временная) и возвращает dst, поэтому «x := e» не плодит копию «x := t». */
static int gen_expr(Node *e, int dst) {
    switch (e->kind) {
    case N_INT: return konst(e->num);
    case N_TRUE: case N_FALSE: return konst(e->kind == N_TRUE);
    case N_VAR: return var(e->str);
    case N_NEG: case N_INDEX: case N_BIN: { /* унарный минус, load a[i], y op z */
        int a = gen_expr(e->kid, -1);
        int b = e->kind == N_NEG ? 0 : gen_expr(e->kid->next, -1);
        int k = e->kind == N_NEG ? I_UN : e->kind == N_INDEX ? I_LOAD : I_BIN;
        if (dst < 0) dst = newtmp();
        ins[nins++] = (Ins){.kind = k, .op = e->kind == N_NEG ? "-" : e->kind == N_INDEX ? "load" : e->str,
                            .dst = dst, .a = a, .b = b};
        return dst;
    }
    case N_CALL: {
        int args[16], n = 0;
        for (Node *x = e->kid; x; x = x->next) args[n++] = gen_expr(x, -1); /* аргументы слева направо */
        if (dst < 0) dst = newtmp();
        if (!strcmp(e->str, "length")) {
            ins[nins++] = (Ins){.kind = I_UN, .op = "length", .dst = dst, .a = args[0]};
            return dst;
        }
        Ins *p = &ins[nins++];
        *p = (Ins){.kind = I_CALL, .fn = e->str, .n = 1, .b = n, .list = opspool + nopool};
        fns[cf].va[dst] = func_find(e->str)->rt[0] == TY_ARR; /* временная может хранить массив — результат вызова */
        opspool[nopool++] = dst;
        for (int k = 0; k < n; k++) opspool[nopool++] = args[k];
        return dst;
    }
    }
    return 0;
}

/* Условие → переходы на lt (истина) и lf (ложь): and/or/-> — с коротким замыканием, прочее — «t := …; if t goto». */
static void gen_cond(Node *e, int lt, int lf) {
    if (e->kind == N_NOT) { gen_cond(e->kid, lf, lt); return; }
    if (e->kind == N_BIN && opclass(e->str) == 'b') { /* or и ->: a истинно → lt, иначе m → b; and: a ложно → lf */
        int m = newlab();
        gen_cond(e->kid, e->str[0] == 'a' ? m : lt, e->str[0] == 'a' ? lf : m);
        gen_lab(m);
        gen_cond(e->kid->next, lt, lf);
        return;
    }
    int t = gen_expr(e, -1); /* сравнение — во временную, затем «if t goto lt; goto lf» */
    ins[nins++] = (Ins){.kind = I_IF, .a = t, .lab = lt};
    ins[nins++] = (Ins){.kind = I_GOTO, .lab = lf};
}

/* Оператор → инструкции; a[i] = v — это a := update(a, i, v); assert/assume — аннотации для верификатора, кода не дают. */
static void gen_stmt(Node *s) {
    if (nins + 256 > (int)(sizeof ins / sizeof *ins) || nopool + 256 > (int)(sizeof opspool / sizeof *opspool)) bail();
    switch (s->kind) {
    case N_BLOCK:
        for (Node *c = s->kid; c; c = c->next) gen_stmt(c);
        break;
    case N_ASSIGN: {
        int x = var(s->kid->str);
        int v = gen_expr(s->kid->next, x);
        if (v >= 0 && v != x) fns[cf].va[x] = fns[cf].va[v]; /* x := y: массив-источник задает тип x */
        if (v != x) ins[nins++] = (Ins){.kind = I_COPY, .dst = x, .a = v}; /* литерал или переменная */
        break;
    }
    case N_UPDATE: { /* индекс и значение — во временные: a является и аргументом, и результатом */
        int i = gen_expr(s->kid->next, -1);
        int v = gen_expr(s->kid->next->next, -1);
        int a = var(s->kid->str);
        fns[cf].va[a] = true;
        ins[nins++] = (Ins){.kind = I_UPD, .dst = a, .a = a, .b = i, .c = v};
        break;
    }
    case N_MASSIGN: {
        Node *call = s->kid->next;
        Func *fn = func_find(call->str);
        int args[16], res[16], n = 0, m = 0;
        for (Node *x = call->kid; x; x = x->next) args[n++] = gen_expr(x, -1);
        for (Node *x = s->kid->kid; x; x = x->next, m++) {
            res[m] = var(x->str);
            fns[cf].va[res[m]] = fn->rt[m] == TY_ARR; /* тип результата — из сигнатуры */
        }
        Ins *p = &ins[nins++];
        *p = (Ins){.kind = I_CALL, .fn = call->str, .n = m, .b = n, .list = opspool + nopool};
        for (int k = 0; k < m; k++) opspool[nopool++] = res[k];
        for (int k = 0; k < n; k++) opspool[nopool++] = args[k];
        break;
    }
    case N_IF: {
        Node *el = s->kid->next->next; /* узел else или 0 */
        int lt = newlab();
        int le = el ? newlab() : 0;
        int lend = newlab();
        gen_cond(s->kid, lt, el ? le : lend);
        gen_lab(lt);
        gen_stmt(s->kid->next);
        if (el) {
            ins[nins++] = (Ins){.kind = I_GOTO, .lab = lend};
            gen_lab(le);
            gen_stmt(el->kid);
        }
        gen_lab(lend);
        break;
    }
    case N_WHILE: {
        Node *body = s->kid->next;
        if (body->kind == N_INVARIANT) body = body->next;
        int lc = newlab();
        int lb = newlab();
        int lend = newlab();
        gen_lab(lc);
        gen_cond(s->kid, lb, lend);
        gen_lab(lb);
        gen_stmt(body);
        ins[nins++] = (Ins){.kind = I_GOTO, .lab = lc};
        gen_lab(lend);
        break;
    }
    case N_ASSERT: case N_ASSUME:
        if (gen_check) gen_check(s); /* код проверок — только когда его порождает проект (бонус) */
        break;
    }
}

/* Функция: параметры, возвраты и uses-локальные получают номера первыми, затем тело и «return возвратов».
   Тип int[] берется из объявления; тип локальной без аннотации выводится при генерации тела
   (копия массива, результат вызова, индексированная запись). */
static void gen_func(Node *d) {
    IFn *f = &fns[cf = nfn++];
    Node *body = d->kid;
    *f = (IFn){.decl = d, .ib = nins};
    nlab = ntmp = 0;
    for (Node *c = d->kid; c; c = c->next) {
        if (c->kind == N_PARAM) { f->va[var(c->str)] = c->num != 0; f->npar++; }
        if (c->kind == N_RETURNS)
            for (Node *r = c->kid; r; r = r->next) { f->va[var(r->str)] = r->num != 0; f->nret++; }
        if (c->kind == N_USES)
            for (Node *u = c->kid; u; u = u->next) f->va[var(u->str)] = u->num == 2;
        body = c;
    }
    gen_stmt(body);
    Ins *p = &ins[nins++];
    *p = (Ins){.kind = I_RET, .n = f->nret, .list = opspool + nopool};
    for (int k = f->npar; k < f->npar + f->nret; k++) opspool[nopool++] = k;
    f->ie = nins;
}

/* Модуль → IR: функции порождают код, формулы — материал для верификатора. */
static void gen_module(Node *m) {
    for (Node *d = m->kid; d; d = d->next)
        if (d->kind == N_FUNC) {
            if (nfn == (int)(sizeof fns / sizeof *fns)) bail();
            gen_func(d);
        }
}

/* ===================== Пункт 2. CFG и базовые блоки ===================== */

/* Блок: диапазон инструкций [b, e) и преемники (не более двух: цель перехода и/или следующий блок). */
typedef struct { int b, e, ns, succ[2]; } Blk;
static Blk blk[4096];
static int cbe;                /* блоки текущей функции: 0..cbe-1, входной — 0 */
static int labblk[1024];       /* labblk[L] — блок с меткой L */

/* Лидеры: первая живая инструкция функции, метки, инструкция после if/goto/return;
   блок кончается перед следующим лидером. Преемники: цель перехода и/или следующий блок. */
static void cfg_build(void) {
    static bool lead[1 << 16];
    IFn *f = &fns[cf];
    int nb = 0;
    bool first = true;
    memset(lead + f->ib, 0, (f->ie - f->ib) * sizeof *lead);
    for (int i = f->ib; i < f->ie; i++) {
        if (ins[i].kind == I_NONE) continue;
        if (first) { lead[i] = true; first = false; }
        if (ins[i].kind == I_LAB) lead[i] = true;
        if (ins[i].kind == I_IF || ins[i].kind == I_GOTO) { lead[labpos[cf][ins[i].lab]] = true; lead[i + 1] = true; }
        if (ins[i].kind == I_RET) lead[i + 1] = true;
    }
    for (int i = f->ib, pend = false; i < f->ie; i++) /* лидер, попавший на удалённую инструкцию, — на следующую живую */
        if (ins[i].kind == I_NONE) pend = pend || lead[i];
        else lead[i] = lead[i] || pend, pend = false;
    for (int i = f->ib; i < f->ie; i++) { /* блоки; labblk заполняется по мере создания */
        if (!lead[i] || ins[i].kind == I_NONE) continue;
        int e = i + 1;
        while (e < f->ie && !lead[e]) e++;
        blk[nb] = (Blk){.b = i, .e = e};
        if (ins[i].kind == I_LAB) labblk[ins[i].lab] = nb;
        nb++;
    }
    cbe = nb;
    for (int b = 0; b < cbe; b++) {
        int i = blk[b].e - 1, k;
        while (ins[i].kind == I_NONE) i--; /* последняя живая инструкция блока */
        k = ins[i].kind;
        if (k == I_GOTO || k == I_IF) blk[b].succ[blk[b].ns++] = labblk[ins[i].lab];
        if (k != I_GOTO && k != I_RET && blk[b].e < f->ie) blk[b].succ[blk[b].ns++] = b + 1;
    }
}

/* ===================== Пункт 5 (общий анализ). Активность переменных: нужна DCE (пункт 3) и графу конфликтов ===================== */

/* Множество переменных — битовая карта и операции над ним. */
#define NW (MAXV / 64)
typedef struct { uint64_t w[NW]; } Set;
#define SSET(s, v) ((s).w[(v) >> 6] |= 1ULL << ((v) & 63))
#define SCLR(s, v) ((s).w[(v) >> 6] &= ~(1ULL << ((v) & 63)))
#define SHAS(s, v) (((s).w[(v) >> 6] >> ((v) & 63)) & 1)

static Set livein[4096]; /* livein[b] — активные на входе в блок b */

/* Указатели на поля-источники инструкции (для чтения и подстановки); возвращает их число. */
static int slots(int i, int *s[]) {
    Ins *p = &ins[i];
    int n = 0, k1 = p->kind == I_CALL ? p->n + p->b : p->n;
    if (p->kind == I_CALL || p->kind == I_RET)
        for (int k = p->kind == I_CALL ? p->n : 0; k < k1; k++) s[n++] = &p->list[k];
    else if (p->kind != I_GOTO && p->kind != I_LAB && p->kind != I_NONE) {
        s[n++] = &p->a;
        if (p->kind != I_COPY && p->kind != I_UN && p->kind != I_IF) s[n++] = &p->b;
        if (p->kind == I_UPD) s[n++] = &p->c;
    }
    return n;
}

/* Переменные-источники инструкции → u (константы отсеяны); возвращает их число. */
static int uses(int i, int *s[], int *u) {
    int n = 0;
    for (int k = slots(i, s); k--;)
        if (*s[k] >= 0) u[n++] = *s[k];
    return n;
}

/* Инструкция определяет единственный результат — dst. */
static bool has_dst(int i) {
    int k = ins[i].kind;
    return k == I_COPY || k == I_BIN || k == I_UN || k == I_LOAD || k == I_UPD;
}

/* Переменные, определяемые инструкцией → d; возвращает их число. */
static int defs(int i, int *d) {
    Ins *p = &ins[i];
    if (p->kind == I_CALL) {
        for (int k = 0; k < p->n; k++) d[k] = p->list[k];
        return p->n;
    }
    if (has_dst(i)) d[0] = p->dst;
    return has_dst(i);
}

/* Шаг назад через инструкцию: активные после нее → активные до нее: in = use ∪ (out \ def). */
static void step(Set *s, int i) {
    int *sl[16], u[16], d[16];
    for (int k = defs(i, d); k--;) SCLR(*s, d[k]);
    for (int k = uses(i, sl, u); k--;) SSET(*s, u[k]);
}

/* Активные на выходе из блока: объединение in по преемникам (у выходного блока — ∅). */
static Set liveout(int b) {
    Set s = {{0}};
    for (int k = 0; k < blk[b].ns; k++)
        for (int w = 0; w < NW; w++) s.w[w] |= livein[blk[b].succ[k]].w[w];
    return s;
}

/* Активность: итерации in(b) = use ∪ (out \ def), out(b) = ∪ in(succ) до неподвижной точки (блоки в обратном порядке). */
static void liveness(void) {
    memset(livein, 0, cbe * sizeof *livein);
    for (bool again = true; again;) {
        again = false;
        for (int b = cbe - 1; b >= 0; b--) {
            Set s = liveout(b);
            for (int i = blk[b].e - 1; i >= blk[b].b; i--) step(&s, i);
            if (memcmp(&s, &livein[b], sizeof s)) { livein[b] = s; again = true; }
        }
    }
}

/* ===================== Пункт 3-4. Локальные оптимизации ===================== */

static bool opt_const, opt_cse, opt_dce, opt_unreach; /* флаги: -fconst, -fcse, -fdce, -funreach и -fno-… */
static int nops[4]; /* сколько инструкций переписала (удалила) каждая оптимизация: const, cse, dce, unreach */

/* Инструкция без побочных эффектов и ошибок выполнения — только такую DCE вправе удалить:
   деление, load, update и вызовы могут завершиться ошибкой, даже если результат не нужен. */
static bool pure(int i) {
    int k = ins[i].kind;
    return k == I_COPY || k == I_UN || (k == I_BIN && strcmp(ins[i].op, "/"));
}

#define ISK(v, c) ((v) < 0 && kons[-1 - (v)] == (c)) /* операнд — константа c */

/* Упрощение одной инструкции: свёртка констант (деление — только без ошибки), x+0, x-0, x-x,
   x*1, x*0, x/1, унарный минус константы; результат переписывается в копию. Возвращает true, если переписала. */
static bool simplify(Ins *p) {
    int a = p->a, b = p->b;
    const char *op = p->op;
#define TOCOPY(x) do { p->kind = I_COPY; p->a = (x); return true; } while (0)
    if (p->kind == I_UN && a < 0) TOCOPY(konst((int32_t)(0u - (uint32_t)kons[-1 - a])));
    if (p->kind != I_BIN) return false;
    if (a < 0 && b < 0) {
        int32_t x = kons[-1 - a], y = kons[-1 - b];
        if (strcmp(op, "/") || y) TOCOPY(konst(calc(op, x, y)));
        return false;
    }
    if (!strcmp(op, "+") && ISK(a, 0)) TOCOPY(b);
    if (!strcmp(op, "+") && ISK(b, 0)) TOCOPY(a);
    if (!strcmp(op, "-") && ISK(b, 0)) TOCOPY(a);
    if (!strcmp(op, "-") && a == b) TOCOPY(konst(0));
    if (!strcmp(op, "*") && ISK(a, 1)) TOCOPY(b);
    if (!strcmp(op, "*") && ISK(b, 1)) TOCOPY(a);
    if (!strcmp(op, "*") && (ISK(a, 0) || ISK(b, 0))) TOCOPY(konst(0));
    if (!strcmp(op, "/") && ISK(b, 1)) TOCOPY(a);
#undef TOCOPY
    return false;
}

/* Проход по блоку вперёд: подстановка известных констант и копий (env), упрощения и локальный CSE
   (tab: чистое выражение → временная, которая его уже вычислила). Возвращает true, если что-то изменилось. */
static bool fold_block(int b) {
    struct { int kind, a, b, t; const char *op; } tab[64];
    int env[MAXV], nt = 0, nv = fns[cf].nv;
    bool ch = false;
    for (int v = 0; v < nv; v++) env[v] = v;
    for (int i = blk[b].b; i < blk[b].e; i++) {
        Ins *p = &ins[i];
        int *sl[16], d[16], nd, k, q, hit;
        if (p->kind == I_NONE || p->kind == I_LAB || p->kind == I_GOTO) continue;
        if (opt_const) {
            bool was = false; /* 1. операнды заменяются известными значениями */
            for (k = slots(i, sl); k--;)
                if (*sl[k] >= 0 && env[*sl[k]] != *sl[k]) { *sl[k] = env[*sl[k]]; was = true; }
            if (simplify(p)) was = true; /* 2. свёртка и алгебраические упрощения */
            if (p->kind == I_IF && p->a < 0) { /* условие известно: переход либо безусловный, либо невозможен */
                p->kind = kons[-1 - p->a] ? I_GOTO : I_NONE;
                was = true;
            }
            if (was) ch = true, nops[0]++;
        }
        nd = defs(i, d); /* 3. переопределение переменной: о ней самой и о ее копиях ничего не известно */
        for (int v = 0; v < nv; v++)
            for (k = 0; k < nd; k++) if (env[v] == d[k]) env[v] = v;
        for (k = 0; k < nd; k++) env[d[k]] = d[k];
        for (k = 0; k < nt; k++) { /* выражения с этим операндом или результатом больше не общие */
            for (hit = q = 0; q < nd; q++) hit |= tab[k].a == d[q] || tab[k].b == d[q] || tab[k].t == d[q];
            if (hit) tab[k] = tab[--nt], k--;
        }
        if (opt_cse && pure(i) && p->kind != I_COPY) { /* 4. общее подвыражение → копия готового результата */
            for (k = 0; k < nt && (tab[k].kind != p->kind || strcmp(tab[k].op, p->op) || tab[k].a != p->a || tab[k].b != p->b); k++);
            if (k < nt) { p->kind = I_COPY; p->a = tab[k].t; ch = true, nops[1]++; }
            else if (nt < 64) tab[nt++] = (typeof(tab[0])){p->kind, p->a, p->b, p->dst, p->op};
        }
        if (p->kind == I_COPY) env[p->dst] = p->a; /* копия: dst известно как ее источник */
    }
    return ch;
}

/* Локальный DCE: обратный проход по блоку; чистая инструкция с результатом, не активным после нее,
   удаляется. Копия «x := t», где t определена непосредственно перед ней и больше не нужна, сливается
   с определением: «t := a + b; r := t» → «r := a + b». */
static bool dce_block(int b) {
    Set s = liveout(b);
    bool ch = false;
    if (!opt_dce) return false;
    for (int i = blk[b].e - 1; i >= blk[b].b; i--) {
        if (ins[i].kind == I_NONE) continue;
        if (pure(i) && !SHAS(s, ins[i].dst)) { ins[i].kind = I_NONE; ch = true, nops[2]++; continue; }
        if (ins[i].kind == I_COPY && ins[i].a >= 0 && !SHAS(s, ins[i].a)) { /* x := t, где t после копии мертва */
            int j = i - 1;
            while (j >= blk[b].b && ins[j].kind == I_NONE) j--; /* предыдущая живая инструкция блока */
            if (j >= blk[b].b && has_dst(j) && ins[j].dst == ins[i].a) {
                ins[j].dst = ins[i].dst;
                ins[i].kind = I_NONE;
                ch = true, nops[2]++;
                continue;
            }
        }
        step(&s, i);
    }
    return ch;
}

/* Недостижимые блоки (после свёртки условий) удаляются вместе с инструкциями; возвращает true, если были. */
static bool unreach(void) {
    bool seen[4096] = {false}, ch = false;
    int stack[4096], n = 0;
    seen[stack[n++] = 0] = true; /* обход в глубину от входного блока */
    while (n) {
        int b = stack[--n];
        for (int k = 0; k < blk[b].ns; k++)
            if (!seen[blk[b].succ[k]]) seen[blk[b].succ[k]] = true, stack[n++] = blk[b].succ[k];
    }
    for (int b = 0; b < cbe; b++)
        if (!seen[b])
            for (int i = blk[b].b; i < blk[b].e; i++)
                if (ins[i].kind != I_NONE) { ins[i].kind = I_NONE; ch = true, nops[3]++; }
    return ch;
}

/* Чистка после удаления недостижимых блоков: «goto L» непосредственно перед «L:» лишний,
   как и метка, на которую больше нет переходов. Возвращает true, если что-то изменилось. */
static bool clean_jumps(void) {
    IFn *f = &fns[cf];
    bool ch = false;
    for (int i = f->ib; i < f->ie; i++) {
        int j, k;
        if (ins[i].kind == I_NONE) continue;
        for (j = i + 1; j < f->ie && ins[j].kind == I_NONE; j++); /* следующая живая инструкция */
        if (ins[i].kind == I_GOTO && j < f->ie && ins[j].kind == I_LAB && ins[j].lab == ins[i].lab) {
            ins[i].kind = I_NONE;
            ch = true, nops[3]++;
        }
        if (ins[i].kind == I_LAB) { /* есть ли живой переход на метку */
            for (k = f->ib; k < f->ie && !((ins[k].kind == I_GOTO || ins[k].kind == I_IF) && ins[k].lab == ins[i].lab); k++);
            if (k == f->ie) { ins[i].kind = I_NONE; ch = true, nops[3]++; }
        }
    }
    return ch;
}

/* Оптимизация функции до неподвижной точки: CFG и активность, локальные проходы по блокам,
   удаление недостижимых блоков и чистка переходов. */
static void optimize(void) {
    for (bool ch = true; ch;) {
        ch = false;
        cfg_build();
        liveness();
        for (int b = 0; b < cbe; b++) ch |= fold_block(b);
        if (ch) liveness(); /* после подстановок активность пересчитывается перед DCE */
        for (int b = 0; b < cbe; b++) ch |= dce_block(b);
        if (opt_unreach) {
            cfg_build(); /* условия могли свернуться — рёбра пересчитываются */
            ch |= unreach();
            ch |= clean_jumps();
        }
    }
}

/* ===================== Пункт 5. Граф конфликтов и жадная раскраска ===================== */

static Set adj[MAXV];           /* adj[x] — переменные, конфликтующие с x */
static int color[MAXV], ncolor; /* color[x] — цвет (0 — переменной нет в IR); ncolor — число цветов */
static int nreg;                /* лимит регистров -r K (0 — без лимита); цвет выше лимита — вытеснение (spill) */

/* Ребро x—y. */
static void edge(int x, int y) { SSET(adj[x], y); SSET(adj[y], x); }

/* Число элементов множества. */
static int scard(Set s) {
    int n = 0;
    for (int w = 0; w < NW; w++) n += __builtin_popcountll(s.w[w]);
    return n;
}

/* Переменные, встречающиеся в IR текущей функции. */
static Set used_set(void) {
    Set s = {{0}};
    int *sl[16], u[16], d[16];
    for (int i = fns[cf].ib; i < fns[cf].ie; i++)
        if (ins[i].kind != I_NONE) {
            for (int k = uses(i, sl, u); k--;) SSET(s, u[k]);
            for (int k = defs(i, d); k--;) SSET(s, d[k]);
        }
    return s;
}

/* Граф конфликтов: обратный проход по блоку с множеством активных — результат инструкции
   конфликтует со всем, что активно после нее; живые на входе в функцию приходят одновременно. */
static void interfere(void) {
    int nv = fns[cf].nv, d[16];
    memset(adj, 0, sizeof adj);
    for (int b = 0; b < cbe; b++) {
        Set s = liveout(b);
        for (int i = blk[b].e - 1; i >= blk[b].b; i--) {
            for (int k = defs(i, d); k--;)
                for (int x = 0; x < nv; x++)
                    if (x != d[k] && SHAS(s, x)) edge(d[k], x);
            step(&s, i);
        }
        if (b == 0)
            for (int x = 0; x < nv; x++)
                for (int y = x + 1; y < nv; y++)
                    if (SHAS(s, x) && SHAS(s, y)) edge(x, y);
    }
}

/* Жадная раскраска: вершины по убыванию степени, каждой — наименьший цвет, не занятый смежными. */
static void coloring(void) {
    Set used = used_set();
    int order[MAXV], deg[MAXV], n = 0, nv = fns[cf].nv;
    memset(color, 0, sizeof color);
    for (int v = 0; v < nv; v++)
        if (SHAS(used, v)) { order[n++] = v; deg[v] = scard(adj[v]); }
    for (int k = 0; k < n; k++) { /* сортировка выбором по убыванию степени */
        int best = k, t;
        for (int j = k + 1; j < n; j++) if (deg[order[j]] > deg[order[best]]) best = j;
        t = order[k], order[k] = order[best], order[best] = t;
    }
    ncolor = 0;
    for (int k = 0; k < n; k++) {
        int v = order[k];
        bool busy[MAXV + 1] = {false};
        for (int x = 0; x < nv; x++) if (SHAS(adj[v], x)) busy[color[x]] = true;
        for (color[v] = 1; busy[color[v]]; color[v]++);
        if (color[v] > ncolor) ncolor = color[v];
    }
}

/* Анализ функции: CFG, активность, граф конфликтов, раскраска. */
static void analyze_fn(int fi) {
    cf = fi;
    cfg_build();
    liveness();
    interfere();
    coloring();
}

/* ===================== Вывод: IR, CFG, граф конфликтов, метрики ===================== */

/* Печать IR текущей функции: заголовок из AST, затем живые инструкции (метки — без отступа). */
static void print_ir(void) {
    char buf[2048];
    Node *d = fns[cf].decl, *r = NULL;
    int k = 0;
    fprintf(out, "function %s(", d->str);
    for (Node *c = d->kid; c; c = c->next)
        if (c->kind == N_PARAM) fprintf(out, "%s%s:%s", k++ ? ", " : "", c->str, c->num ? "int[]" : "int");
    for (Node *c = d->kid; c; c = c->next) if (c->kind == N_RETURNS) r = c->kid;
    fprintf(out, ") returns (");
    for (k = 0; r; r = r->next, k++) fprintf(out, "%s%s:%s", k ? ", " : "", r->str, r->num ? "int[]" : "int");
    fprintf(out, ")\n");
    for (int i = fns[cf].ib; i < fns[cf].ie; i++)
        if (ins[i].kind != I_NONE) fprintf(out, "%s%s\n", ins[i].kind == I_LAB ? "" : "  ", itxt(i, buf));
}

/* Печать CFG текущей функции: текст («B0 -> B1 B2») или DOT (вершина — блок с его инструкциями). */
static void print_cfg(bool dot) {
    char buf[2048];
    fprintf(out, "CFG %s: %d блоков\n", fns[cf].decl->str, cbe);
    if (dot) fprintf(out, "digraph cfg_%s {\n  node [shape=box fontname=Monospace]\n", fns[cf].decl->str);
    for (int b = 0; b < cbe; b++) {
        if (dot) {
            fprintf(out, "  B%d [label=\"B%d", b, b);
            for (int i = blk[b].b; i < blk[b].e; i++)
                if (ins[i].kind != I_NONE) fprintf(out, "\\n%s", itxt(i, buf));
            fprintf(out, "\"];\n");
        } else fprintf(out, "  B%d ->", b);
        for (int k = 0; k < blk[b].ns; k++) {
            if (dot) fprintf(out, "  B%d -> B%d;\n", b, blk[b].succ[k]);
            else fprintf(out, " B%d", blk[b].succ[k]);
        }
        if (!dot) fprintf(out, "%s\n", blk[b].ns ? "" : " выход");
    }
    if (dot) fprintf(out, "}\n\n");
}

/* Печать графа конфликтов с раскраской: текст («x -> R1: конфликты») или DOT (цвет — в подписи вершины). */
static void print_graph(bool dot) {
    Set used = used_set();
    int nv = fns[cf].nv;
    fprintf(out, "Граф конфликтов %s: %d вершин (было %d), цветов %d (было %d)\n",
            fns[cf].decl->str, scard(used), fns[cf].nv0, ncolor, fns[cf].nc0);
    if (dot) fprintf(out, "graph interf_%s {\n", fns[cf].decl->str);
    for (int x = 0; x < nv; x++) {
        if (!SHAS(used, x)) continue;
        if (dot) fprintf(out, "  \"%s\" [label=\"%s: R%d\"];\n", fns[cf].vn[x], fns[cf].vn[x], color[x]); /* имя — в кавычках: не мешают ключевые слова DOT */
        else {
            fprintf(out, "  %s -> R%d:", fns[cf].vn[x], color[x]);
            for (int y = 0; y < nv; y++) if (SHAS(adj[x], y)) fprintf(out, " %s", fns[cf].vn[y]);
            if (nreg && color[x] > nreg) fprintf(out, "  (spill)");
            fputc('\n', out);
        }
        for (int y = x + 1; y < nv; y++)
            if (dot && SHAS(adj[x], y)) fprintf(out, "  \"%s\" -- \"%s\";\n", fns[cf].vn[x], fns[cf].vn[y]);
    }
    if (dot) fprintf(out, "}\n\n");
}

/* Метрики текущей функции: число живых инструкций и число переменных в них. */
static int count_ins(void) {
    int n = 0;
    for (int i = fns[cf].ib; i < fns[cf].ie; i++) n += ins[i].kind != I_NONE;
    return n;
}

/* ===================== Проверка корректности: исполнение IR до и после оптимизаций ===================== */

/* Значение: число либо массив (arr — индекс в пуле arrs). Массивы неизменяемы: update создает новый,
   поэтому копия «b := a» — копия ссылки, и оптимизации вправе заменять b на a. */
typedef struct { int32_t k; int arr; } Val;
typedef struct { int off, len; } Arr;
static Arr arrs[1 << 14];
static int32_t adata[1 << 20];
static int narr, nada, depth; /* заполнение пула массивов и глубина вызовов */

/* Значение операнда в кадре r. */
static Val value(Val *r, int v) { return v < 0 ? (Val){kons[-1 - v], -1} : r[v]; }

/* Функция IR по имени или -1. */
static int ir_find(const char *name) {
    for (int f = 0; f < nfn; f++)
        if (!strcmp(fns[f].decl->str, name)) return f;
    return -1;
}

/* Новый массив из нулей длины len в пуле; возвращает его индекс. */
static int newarr(long len) {
    if (narr == (int)(sizeof arrs / sizeof *arrs) || nada + len > (long)(sizeof adata / sizeof *adata)) fail("нехватка памяти");
    arrs[narr] = (Arr){nada, (int)len};
    memset(adata + nada, 0, len * sizeof *adata);
    nada += (int)len;
    return narr++;
}

/* Исполняет функцию fi с аргументами args, результаты — в res (кадр r — значения ее переменных). */
static void exec(int fi, Val *args, Val *res) {
    IFn *f = &fns[fi];
    Val r[f->nv], ga[16], gr[16];
    int pc = f->ib, g;
    Arr *s;
    if (++depth > 4096) fail("слишком глубокая рекурсия");
    for (int k = 0; k < f->npar; k++) r[k] = args[k];
    for (int k = f->npar; k < f->nv; k++) /* локальные и возвращаемые int[] содержат пустой массив */
        if (f->va[k]) r[k] = (Val){0, newarr(0)};
    for (;;) {
        Ins *p = &ins[pc++];
        switch (p->kind) {
        case I_NONE: case I_LAB: break;
        case I_COPY: r[p->dst] = value(r, p->a); break;
        case I_BIN: r[p->dst] = (Val){calc(p->op, value(r, p->a).k, value(r, p->b).k), -1}; break;
        case I_UN: /* унарный минус либо length */
            if (p->op[0] == '-') r[p->dst] = (Val){(int32_t)(0u - (uint32_t)value(r, p->a).k), -1};
            else r[p->dst] = (Val){arrs[r[p->a].arr].len, -1};
            break;
        case I_LOAD: case I_UPD: {
            int32_t i = value(r, p->b).k;
            int n;
            s = &arrs[r[p->a].arr];
            if (i < 0) fail("выход за границы массива"); /* запись по отрицательному индексу */
            if (p->kind == I_LOAD) { /* чтение допустимо при 0 <= i < length */
                if (i >= s->len) fail("выход за границы массива");
                r[p->dst] = (Val){adata[s->off + i], -1};
                break;
            }
            n = newarr(i < s->len ? s->len : (long)i + 1); /* запись за конец растягивает массив нулями */
            memcpy(adata + arrs[n].off, adata + s->off, s->len * sizeof *adata);
            adata[arrs[n].off + i] = value(r, p->c).k;
            r[p->dst] = (Val){0, n};
            break;
        }
        case I_IF: if (value(r, p->a).k) pc = labpos[fi][p->lab]; break;
        case I_GOTO: pc = labpos[fi][p->lab]; break;
        case I_CALL:
            g = ir_find(p->fn);
            for (int k = 0; k < p->b; k++) ga[k] = value(r, p->list[p->n + k]);
            exec(g, ga, gr);
            for (int k = 0; k < p->n; k++) r[p->list[k]] = gr[k];
            break;
        case I_RET:
            for (int k = 0; k < p->n; k++) res[k] = value(r, p->list[k]);
            depth--;
            return;
        }
    }
}

/* Исполняет «имя аргументы…» (аргумент — число или [a,b,…]); в buf — «имя(аргументы) = результат»
   либо «имя(аргументы) → исключение: …». */
static void run_txt(const char *spec, char *buf) {
    static char sp[4096];
    char *w[64], *a;
    int nw = 0, fi, off;
    Val args[16], res[16];
    strcpy(sp, spec);
    for (a = strtok(sp, " "); a; a = strtok(NULL, " ")) w[nw++] = a;
    fi = ir_find(w[0]);
    narr = nada = depth = 0;
    strcat(strcpy(buf, w[0]), "(");
    for (int k = 1; k < nw; k++) strcat(strcat(buf, k > 1 ? ", " : ""), w[k]);
    strcat(buf, ") ");
    if (fi < 0 || fns[fi].npar != nw - 1) { strcat(buf, "→ нет такой функции или неверное число аргументов"); return; }
    if (setjmp(runerr)) { strcat(strcat(buf, "→ исключение: "), runmsg); return; }
    for (int k = 0; k < fns[fi].npar; k++) {
        if (*w[k + 1] != '[') { args[k] = (Val){(int32_t)strtol(w[k + 1], NULL, 10), -1}; continue; }
        for (a = w[k + 1] + 1, off = nada; *a; a++)
            if (*a == '-' || (*a >= '0' && *a <= '9')) adata[nada++] = (int32_t)strtol(a, &a, 10);
        args[k] = (Val){0, narr};
        arrs[narr++] = (Arr){off, nada - off};
    }
    exec(fi, args, res);
    strcat(buf, "= ");
    for (int k = 0; k < fns[fi].nret; k++) {
        if (k) strcat(buf, ", ");
        if (res[k].arr < 0) sprintf(buf + strlen(buf), "%d", res[k].k);
        else { /* массив: [a, b, …]; длиннее 32 элементов — с многоточием и длиной */
            Arr *s = &arrs[res[k].arr];
            int n = s->len < 32 ? s->len : 32;
            strcat(buf, "[");
            for (int j = 0; j < n; j++) sprintf(buf + strlen(buf), j ? ", %d" : "%d", adata[s->off + j]);
            if (n < s->len) sprintf(buf + strlen(buf), ", … (%d элементов)", s->len);
            strcat(buf, "]");
        }
    }
}

/* ===================== Пункт 6. Прогон модуля и отчёт ===================== */

static bool dot, quiet, show_ast, run_ok; /* --dot, -q, --ast; run_ok — исполнение до/после совпало */
static const char *run_spec;              /* «имя аргументы…» из --run (0 — брать main без параметров, если есть) */

/* Front-end HW3 (как analyze, но возвращает корень AST); *kind: 0 — ок, 1/2 — синтаксические/семантические ошибки. */
static Node *front(const char *src, size_t len, int *kind) {
    nsem = nfunc = nsym = nscope = 0;
    Node *m = parse_program(src, len);
    if (!nerr) check_module(m);
    *kind = nerr ? 1 : nsem ? 2 : 0;
    return m;
}

/* Модуль: front-end → IR → оптимизация всех функций → анализ. Отчёт (если report): IR до и после,
   CFG, граф конфликтов с раскраской, метрики, исполнение до/после. Возвращает код из front. */
static int compile(const char *src, size_t len, bool report) {
    char spec[1024] = "", res[2][8192] = {{0}};
    int kind, mt[6] = {0}; /* метрики до и после: инструкции, переменные, максимум цветов */
    Node *m = front(src, len, &kind);
    if (kind) return kind;
    if (show_ast) { annot = true; dump(out, m->kid, 0); annot = false; }
    nins = nopool = nfn = nkonst = 0;
    vsp = 0;
    memset(nops, 0, sizeof nops);
    gen_module(m);
    if (run_spec) snprintf(spec, sizeof spec, "%s", run_spec);
    else if (ir_find("main") >= 0 && !fns[ir_find("main")].npar) strcpy(spec, "main");
    for (int f = 0; f < nfn; f++) {
        analyze_fn(f);
        fns[f].nv0 = scard(used_set()), fns[f].nc0 = ncolor; /* метрики функции до оптимизаций */
        mt[0] += count_ins(), mt[1] += fns[f].nv0;
        if (ncolor > mt[2]) mt[2] = ncolor;
    }
    if (*spec) run_txt(spec, res[0]);
    if (report)
        for (int f = 0; f < nfn; f++) {
            if (!f) fprintf(out, "=== IR до оптимизаций ===\n");
            cf = f;
            print_ir();
        }
    for (int f = 0; f < nfn; f++) { cf = f; optimize(); }
    for (int f = 0; f < nfn; f++) {
        analyze_fn(f);
        mt[3] += count_ins(), mt[4] += scard(used_set());
        if (ncolor > mt[5]) mt[5] = ncolor;
    }
    run_ok = true;
    if (*spec) { run_txt(spec, res[1]); run_ok = !strcmp(res[0], res[1]); }
    if (report) {
        fprintf(out, "=== IR после оптимизаций ===\n");
        for (int f = 0; f < nfn; f++) { cf = f; print_ir(); }
        fprintf(out, "=== CFG ===\n"); /* анализ хранится только для текущей функции — поэтому повторяется */
        for (int f = 0; f < nfn; f++) { analyze_fn(f); print_cfg(dot); }
        fprintf(out, "Метрики: инструкций %d → %d, переменных %d → %d, цветов %d → %d\n",
                mt[0], mt[3], mt[1], mt[4], mt[2], mt[5]);
        fprintf(out, "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано %d; "
                     "CSE — заменено %d; DCE — удалено %d; недостижимые блоки и переходы — удалено %d\n",
                nops[0], nops[1], nops[2], nops[3]);
        fprintf(out, "=== Граф конфликтов ===\n");
        for (int f = 0; f < nfn; f++) { analyze_fn(f); print_graph(dot); }
        if (*spec) fprintf(out, "Исполнение:\n  до:    %s\n  после: %s\n  %s\n",
                           res[0], res[1], run_ok ? "совпадает" : "РАСХОЖДЕНИЕ");
    }
    return 0;
}

/* ===================== Пункт 7. Тесты ===================== */

/* Тесты {имя, программа, запуск, выключенные оптимизации, ожидание}: ожидание — оптимизированный IR
   модуля (заголовок функции и инструкции), CFG (число блоков и рёбра) и результат запуска после оптимизаций. */
static const struct { const char *name, *src, *run, *off, *want; } IRT[] = {
    {"свёртка констант", "main() returns r:int { r = 1 + 2 * 3; }", "main", "",
     "function main() returns (r:int)\n"
     "  return 7\n"
     "=== CFG ===\n"
     "CFG main: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 3 → 1, переменных 2 → 0, цветов 1 → 0\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 3; CSE — заменено 0; DCE — удалено 2; недостижимые блоки и переходы — удалено 0\n"
     "  после: main() = 7\n"},
    {"алгебраические упрощения",
     "f(x:int) returns r:int { r = x + 0; r = r * 1; r = r - 0; r = r * 0 + 7; }", "f 5", "",
     "function f(x:int) returns (r:int)\n"
     "  return 7\n"
     "=== CFG ===\n"
     "CFG f: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 6 → 1, переменных 3 → 0, цветов 1 → 0\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 6; CSE — заменено 0; DCE — удалено 5; недостижимые блоки и переходы — удалено 0\n"
     "  после: f(5) = 7\n"},
    {"распространение копий", "f(x:int) returns r:int { y = x; z = y; r = z + z; }", "f 3", "",
     "function f(x:int) returns (r:int)\n"
     "  r := x + x\n"
     "  return r\n"
     "=== CFG ===\n"
     "CFG f: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 4 → 2, переменных 4 → 2, цветов 1 → 1\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 2; CSE — заменено 0; DCE — удалено 2; недостижимые блоки и переходы — удалено 0\n"
     "  после: f(3) = 6\n"},
    {"if/else: ветка then", "abs(x:int) returns r:int { if (x < 0) r = -x; else r = x; }", "abs -5", "",
     "function abs(x:int) returns (r:int)\n"
     "  t1 := x < 0\n"
     "  if t1 goto L1\n"
     "  goto L2\n"
     "L1:\n"
     "  r := - x\n"
     "  goto L3\n"
     "L2:\n"
     "  r := x\n"
     "L3:\n"
     "  return r\n"
     "=== CFG ===\n"
     "CFG abs: 5 блоков\n"
     "  B0 -> B2 B1\n"
     "  B1 -> B3\n"
     "  B2 -> B4\n"
     "  B3 -> B4\n"
     "  B4 -> выход\n"
     "Метрики: инструкций 10 → 10, переменных 3 → 3, цветов 2 → 2\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
     "  после: abs(-5) = 5\n"},
    {"if/else: ветка else", "abs(x:int) returns r:int { if (x < 0) r = -x; else r = x; }", "abs 7", "",
     "function abs(x:int) returns (r:int)\n"
     "  t1 := x < 0\n"
     "  if t1 goto L1\n"
     "  goto L2\n"
     "L1:\n"
     "  r := - x\n"
     "  goto L3\n"
     "L2:\n"
     "  r := x\n"
     "L3:\n"
     "  return r\n"
     "=== CFG ===\n"
     "CFG abs: 5 блоков\n"
     "  B0 -> B2 B1\n"
     "  B1 -> B3\n"
     "  B2 -> B4\n"
     "  B3 -> B4\n"
     "  B4 -> выход\n"
     "Метрики: инструкций 10 → 10, переменных 3 → 3, цветов 2 → 2\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
     "  после: abs(7) = 7\n"},
    {"константное условие: недостижимая ветка удаляется",
     "cls() returns r:int { if (1 < 2) r = 10; else r = 20; }", "cls", "",
     "function cls() returns (r:int)\n"
     "  return 10\n"
     "=== CFG ===\n"
     "CFG cls: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 10 → 1, переменных 2 → 0, цветов 1 → 0\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 3; CSE — заменено 0; DCE — удалено 2; недостижимые блоки и переходы — удалено 7\n"
     "  после: cls() = 10\n"},
    {"цикл while",
     "sum(n:int) returns r:int { i = 0; r = 0; while (i < n) { r = r + i; i = i + 1; } }", "sum 5", "",
     "function sum(n:int) returns (r:int)\n"
     "  i := 0\n"
     "  r := 0\n"
     "L1:\n"
     "  t1 := i < n\n"
     "  if t1 goto L2\n"
     "  goto L3\n"
     "L2:\n"
     "  r := r + i\n"
     "  i := i + 1\n"
     "  goto L1\n"
     "L3:\n"
     "  return r\n"
     "=== CFG ===\n"
     "CFG sum: 5 блоков\n"
     "  B0 -> B1\n"
     "  B1 -> B3 B2\n"
     "  B2 -> B4\n"
     "  B3 -> B1\n"
     "  B4 -> выход\n"
     "Метрики: инструкций 12 → 12, переменных 4 → 4, цветов 4 → 4\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
     "  после: sum(5) = 10\n"},
    {"короткое замыкание and: второй операнд не вычисляется",
     "f(a:int[], i:int) returns r:int { if (i < length(a) and a[i] > 0) r = 1; else r = 0; }", "f [3,1] 5", "",
     "function f(a:int[], i:int) returns (r:int)\n"
     "  t1 := length a\n"
     "  t2 := i < t1\n"
     "  if t2 goto L4\n"
     "  goto L2\n"
     "L4:\n"
     "  t3 := load a[i]\n"
     "  t4 := t3 > 0\n"
     "  if t4 goto L1\n"
     "  goto L2\n"
     "L1:\n"
     "  r := 1\n"
     "  goto L3\n"
     "L2:\n"
     "  r := 0\n"
     "L3:\n"
     "  return r\n"
     "=== CFG ===\n"
     "CFG f: 7 блоков\n"
     "  B0 -> B2 B1\n"
     "  B1 -> B5\n"
     "  B2 -> B4 B3\n"
     "  B3 -> B5\n"
     "  B4 -> B6\n"
     "  B5 -> B6\n"
     "  B6 -> выход\n"
     "Метрики: инструкций 16 → 16, переменных 7 → 7, цветов 3 → 3\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
     "  после: f([3,1], 5) = 0\n"},
    {"короткое замыкание and: оба операнда вычисляются",
     "f(a:int[], i:int) returns r:int { if (i < length(a) and a[i] > 0) r = 1; else r = 0; }", "f [3,1] 0", "",
     "function f(a:int[], i:int) returns (r:int)\n"
     "  t1 := length a\n"
     "  t2 := i < t1\n"
     "  if t2 goto L4\n"
     "  goto L2\n"
     "L4:\n"
     "  t3 := load a[i]\n"
     "  t4 := t3 > 0\n"
     "  if t4 goto L1\n"
     "  goto L2\n"
     "L1:\n"
     "  r := 1\n"
     "  goto L3\n"
     "L2:\n"
     "  r := 0\n"
     "L3:\n"
     "  return r\n"
     "=== CFG ===\n"
     "CFG f: 7 блоков\n"
     "  B0 -> B2 B1\n"
     "  B1 -> B5\n"
     "  B2 -> B4 B3\n"
     "  B3 -> B5\n"
     "  B4 -> B6\n"
     "  B5 -> B6\n"
     "  B6 -> выход\n"
     "Метрики: инструкций 16 → 16, переменных 7 → 7, цветов 3 → 3\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
     "  после: f([3,1], 0) = 1\n"},
    {"or с коротким замыканием: чистка goto не теряет цель условного перехода",
     "f(p:int) returns r:int { i = 0; while (i < 1 and (p < 3 or (p < 9 and p == 8))) i = i + 1; r = i; }", "f 5", "",
     "function f(p:int) returns (r:int)\n"
     "  i := 0\n"
     "L1:\n"
     "  t1 := i < 1\n"
     "  if t1 goto L4\n"
     "  goto L3\n"
     "L4:\n"
     "  t2 := p < 3\n"
     "  if t2 goto L2\n"
     "  t3 := p < 9\n"
     "  if t3 goto L6\n"
     "  goto L3\n"
     "L6:\n"
     "  t4 := p == 8\n"
     "  if t4 goto L2\n"
     "  goto L3\n"
     "L2:\n"
     "  i := i + 1\n"
     "  goto L1\n"
     "L3:\n"
     "  return i\n"
     "=== CFG ===\n"
     "CFG f: 10 блоков\n"
     "  B0 -> B1\n"
     "  B1 -> B3 B2\n"
     "  B2 -> B9\n"
     "  B3 -> B8 B4\n"
     "  B4 -> B6 B5\n"
     "  B5 -> B9\n"
     "  B6 -> B8 B7\n"
     "  B7 -> B9\n"
     "  B8 -> B1\n"
     "  B9 -> выход\n"
     "Метрики: инструкций 23 → 20, переменных 7 → 6, цветов 3 → 3\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 1; CSE — заменено 0; DCE — удалено 1; недостижимые блоки и переходы — удалено 2\n"
     "  после: f(5) = 0\n"},
    {"вложенный if и dangling else",
     "choose(x:int, y:int) returns r:int { if (x > y) if (x > 0) r = x; else r = y; else r = y; }", "choose 3 2", "",
     "function choose(x:int, y:int) returns (r:int)\n"
     "  t1 := x > y\n"
     "  if t1 goto L1\n"
     "  goto L2\n"
     "L1:\n"
     "  t2 := x > 0\n"
     "  if t2 goto L4\n"
     "  goto L5\n"
     "L4:\n"
     "  r := x\n"
     "  goto L6\n"
     "L5:\n"
     "  r := y\n"
     "L6:\n"
     "  goto L3\n"
     "L2:\n"
     "  r := y\n"
     "L3:\n"
     "  return r\n"
     "=== CFG ===\n"
     "CFG choose: 9 блоков\n"
     "  B0 -> B2 B1\n"
     "  B1 -> B7\n"
     "  B2 -> B4 B3\n"
     "  B3 -> B5\n"
     "  B4 -> B6\n"
     "  B5 -> B6\n"
     "  B6 -> B8\n"
     "  B7 -> B8\n"
     "  B8 -> выход\n"
     "Метрики: инструкций 18 → 18, переменных 5 → 5, цветов 3 → 3\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
     "  после: choose(3, 2) = 3\n"},
    {"вызовы функций",
     "add(a:int, b:int) returns r:int { r = a + b; } main() returns r:int { r = add(2, 3) * add(0, 1); }", "main", "",
     "function add(a:int, b:int) returns (r:int)\n"
     "  r := a + b\n"
     "  return r\n"
     "function main() returns (r:int)\n"
     "  t1 := call add(2, 3)\n"
     "  t2 := call add(0, 1)\n"
     "  r := t1 * t2\n"
     "  return r\n"
     "=== CFG ===\n"
     "CFG add: 1 блоков\n"
     "  B0 -> выход\n"
     "CFG main: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 6 → 6, переменных 6 → 6, цветов 2 → 2\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
     "  после: main() = 5\n"},
    {"множественный возврат",
     "swap(a:int, b:int) returns x:int, y:int { x = b; y = a; } main() returns r:int { x, y = swap(1, 2); r = x - y; }",
     "main", "",
     "function swap(a:int, b:int) returns (x:int, y:int)\n"
     "  return b, a\n"
     "function main() returns (r:int)\n"
     "  x, y := call swap(1, 2)\n"
     "  r := x - y\n"
     "  return r\n"
     "=== CFG ===\n"
     "CFG swap: 1 блоков\n"
     "  B0 -> выход\n"
     "CFG main: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 6 → 4, переменных 7 → 5, цветов 2 → 2\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 1; CSE — заменено 0; DCE — удалено 2; недостижимые блоки и переходы — удалено 0\n"
     "  после: main() = 1\n"},
    {"рекурсия", "fact(n:int) returns r:int { if (n == 0) r = 1; else r = n * fact(n - 1); }", "fact 5", "",
     "function fact(n:int) returns (r:int)\n"
     "  t1 := n == 0\n"
     "  if t1 goto L1\n"
     "  goto L2\n"
     "L1:\n"
     "  r := 1\n"
     "  goto L3\n"
     "L2:\n"
     "  t2 := n - 1\n"
     "  t3 := call fact(t2)\n"
     "  r := n * t3\n"
     "L3:\n"
     "  return r\n"
     "=== CFG ===\n"
     "CFG fact: 5 блоков\n"
     "  B0 -> B2 B1\n"
     "  B1 -> B3\n"
     "  B2 -> B4\n"
     "  B3 -> B4\n"
     "  B4 -> выход\n"
     "Метрики: инструкций 12 → 12, переменных 5 → 5, цветов 2 → 2\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
     "  после: fact(5) = 120\n"},
    {"DCE: мёртвый код", "main() returns r:int { r = 1; a = 2; b = a + 3; r = 5; }", "main", "",
     "function main() returns (r:int)\n"
     "  return 5\n"
     "=== CFG ===\n"
     "CFG main: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 5 → 1, переменных 3 → 0, цветов 1 → 0\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 2; CSE — заменено 0; DCE — удалено 4; недостижимые блоки и переходы — удалено 0\n"
     "  после: main() = 5\n"},
    {"DCE сохраняет мёртвое деление", "main() returns r:int { q = 7 / 0; r = 1; }", "main", "",
     "function main() returns (r:int)\n"
     "  q := 7 / 0\n"
     "  return 1\n"
     "=== CFG ===\n"
     "CFG main: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 3 → 2, переменных 2 → 1, цветов 1 → 1\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 1; CSE — заменено 0; DCE — удалено 1; недостижимые блоки и переходы — удалено 0\n"
     "  после: main() → исключение: деление на ноль\n"},
    {"локальный CSE", "f(a:int, b:int) returns r:int { r = (a + b) * (a + b) + a * 0; }", "f 2 3", "",
     "function f(a:int, b:int) returns (r:int)\n"
     "  t1 := a + b\n"
     "  t3 := t1 * t1\n"
     "  return t3\n"
     "=== CFG ===\n"
     "CFG f: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 6 → 3, переменных 7 → 4, цветов 3 → 2\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 4; CSE — заменено 1; DCE — удалено 3; недостижимые блоки и переходы — удалено 0\n"
     "  после: f(2, 3) = 25\n"},
    {"CSE: результат-переменная переопределена — замены нет",
     "f(a:int, b:int) returns r:int { r = a + b; r = 7; u = (a + b) * 2; r = u; }", "f 2 3", "",
     "function f(a:int, b:int) returns (r:int)\n"
     "  t1 := a + b\n"
     "  u := t1 * 2\n"
     "  return u\n"
     "=== CFG ===\n"
     "CFG f: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 6 → 3, переменных 5 → 4, цветов 3 → 2\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 1; CSE — заменено 0; DCE — удалено 3; недостижимые блоки и переходы — удалено 0\n"
     "  после: f(2, 3) = 10\n"},
    {"массивы: копия, update, load", "upd(a:int[]) returns b:int[] { b = a; b[0] = 1; r = b[0]; }", "upd [5,6]", "",
     "function upd(a:int[]) returns (b:int[])\n"
     "  b := update(a, 0, 1)\n"
     "  r := load b[0]\n"
     "  return b\n"
     "=== CFG ===\n"
     "CFG upd: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 4 → 3, переменных 3 → 3, цветов 2 → 2\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 1; CSE — заменено 0; DCE — удалено 1; недостижимые блоки и переходы — удалено 0\n"
     "  после: upd([5,6]) = [1, 6]\n"},
    {"массивы: выход за границы в load", "f(a:int[]) returns r:int { r = a[5]; }", "f [1,2]", "",
     "function f(a:int[]) returns (r:int)\n"
     "  r := load a[5]\n"
     "  return r\n"
     "=== CFG ===\n"
     "CFG f: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 2 → 2, переменных 2 → 2, цветов 1 → 1\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
     "  после: f([1,2]) → исключение: выход за границы массива\n"},
    {"массивы: запись за конец растягивает массив нулями",
     "g(a:int[], i:int) returns b:int[] { b = a; b[i] = 1; }", "g [1,2] 4", "", 
          "function g(a:int[], i:int) returns (b:int[])\n"
          "  b := update(a, i, 1)\n"
          "  return b\n"
          "=== CFG ===\n"
          "CFG g: 1 блоков\n"
          "  B0 -> выход\n"
          "Метрики: инструкций 3 → 2, переменных 3 → 3, цветов 2 → 2\n"
          "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 1; CSE — заменено 0; DCE — удалено 1; недостижимые блоки и переходы — удалено 0\n"
          "  после: g([1,2], 4) = [1, 2, 0, 0, 1]\n"},
    {"массивы: запись по отрицательному индексу — исключение",
     "g(a:int[], i:int) returns b:int[] { b = a; b[i] = 1; }", "g [1,2] -1", "", 
          "function g(a:int[], i:int) returns (b:int[])\n"
          "  b := update(a, i, 1)\n"
          "  return b\n"
          "=== CFG ===\n"
          "CFG g: 1 блоков\n"
          "  B0 -> выход\n"
          "Метрики: инструкций 3 → 2, переменных 3 → 3, цветов 2 → 2\n"
          "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 1; CSE — заменено 0; DCE — удалено 1; недостижимые блоки и переходы — удалено 0\n"
          "  после: g([1,2], -1) → исключение: выход за границы массива\n"},
    {"массивы: пустой массив при входе и расширение записью",
     "growarray() returns a:int[] { a[0] = 42; a[3] = 17; }", "growarray", "", 
          "function growarray() returns (a:int[])\n"
          "  a := update(a, 0, 42)\n"
          "  a := update(a, 3, 17)\n"
          "  return a\n"
          "=== CFG ===\n"
          "CFG growarray: 1 блоков\n"
          "  B0 -> выход\n"
          "Метрики: инструкций 3 → 3, переменных 1 → 1, цветов 1 → 1\n"
          "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
          "  после: growarray() = [42, 0, 0, 17]\n"},
    {"массивы: неинициализированная int[]-локальная пуста",
     "f() returns r:int uses t:int[] { r = length(t); }", "f", "", 
          "function f() returns (r:int)\n"
          "  r := length t\n"
          "  return r\n"
          "=== CFG ===\n"
          "CFG f: 1 блоков\n"
          "  B0 -> выход\n"
          "Метрики: инструкций 2 → 2, переменных 2 → 2, цветов 1 → 1\n"
          "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
          "  после: f() = 0\n"},
    {"INT_MIN / -1 — переполнение по модулю, а не ошибка",
     "f(x:int) returns r:int { r = x / -1; }", "f -2147483648", "", 
          "function f(x:int) returns (r:int)\n"
          "  r := x / -1\n"
          "  return r\n"
          "=== CFG ===\n"
          "CFG f: 1 блоков\n"
          "  B0 -> выход\n"
          "Метрики: инструкций 3 → 2, переменных 3 → 2, цветов 2 → 1\n"
          "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 2; CSE — заменено 0; DCE — удалено 1; недостижимые блоки и переходы — удалено 0\n"
          "  после: f(-2147483648) = -2147483648\n"},
    {"вывод int[] по индексированной записи",
     "f() returns r:int { a[0] = 1; a[1] = a[0] + 1; r = length(a); }", "f", "", 
          "function f() returns (r:int)\n"
          "  a := update(a, 0, 1)\n"
          "  t1 := load a[0]\n"
          "  t2 := t1 + 1\n"
          "  a := update(a, 1, t2)\n"
          "  r := length a\n"
          "  return r\n"
          "=== CFG ===\n"
          "CFG f: 1 блоков\n"
          "  B0 -> выход\n"
          "Метрики: инструкций 6 → 6, переменных 4 → 4, цветов 2 → 2\n"
          "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
          "  после: f() = 2\n"},
    {"assert/assume — аннотации, кода не дают",
     "safe_div(x:int, y:int) returns r:int { assume y != 0; r = x / y; assert r * y == x; }", "safe_div 7 2", "",
     "function safe_div(x:int, y:int) returns (r:int)\n"
     "  r := x / y\n"
     "  return r\n"
     "=== CFG ===\n"
     "CFG safe_div: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 2 → 2, переменных 3 → 3, цветов 2 → 2\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
     "  после: safe_div(7, 2) = 3\n"},
    {"цикл с ветвлением внутри",
     "minmax(a:int[]) returns mn:int, mx:int { mn = a[0]; mx = a[0]; i = 1; while (i < length(a)) "
     "{ if (a[i] < mn) mn = a[i]; if (a[i] > mx) mx = a[i]; i = i + 1; } }", "minmax [3,1,4]", "",
     "function minmax(a:int[]) returns (mn:int, mx:int)\n"
     "  mn := load a[0]\n"
     "  mx := load a[0]\n"
     "  i := 1\n"
     "L1:\n"
     "  t1 := length a\n"
     "  t2 := i < t1\n"
     "  if t2 goto L2\n"
     "  goto L3\n"
     "L2:\n"
     "  t3 := load a[i]\n"
     "  t4 := t3 < mn\n"
     "  if t4 goto L4\n"
     "  goto L5\n"
     "L4:\n"
     "  mn := load a[i]\n"
     "L5:\n"
     "  t5 := load a[i]\n"
     "  t6 := t5 > mx\n"
     "  if t6 goto L6\n"
     "  goto L7\n"
     "L6:\n"
     "  mx := load a[i]\n"
     "L7:\n"
     "  i := i + 1\n"
     "  goto L1\n"
     "L3:\n"
     "  return mn, mx\n"
     "=== CFG ===\n"
     "CFG minmax: 11 блоков\n"
     "  B0 -> B1\n"
     "  B1 -> B3 B2\n"
     "  B2 -> B10\n"
     "  B3 -> B5 B4\n"
     "  B4 -> B6\n"
     "  B5 -> B6\n"
     "  B6 -> B8 B7\n"
     "  B7 -> B9\n"
     "  B8 -> B9\n"
     "  B9 -> B1\n"
     "  B10 -> выход\n"
     "Метрики: инструкций 27 → 27, переменных 10 → 10, цветов 5 → 5\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
     "  после: minmax([3,1,4]) = 1, 4\n"},
    {"флаг -O0: IR не меняется", "main() returns r:int { r = 1 + 2 * 3; }", "main", "const,cse,dce,unreach",
     "function main() returns (r:int)\n"
     "  t1 := 2 * 3\n"
     "  r := 1 + t1\n"
     "  return r\n"
     "=== CFG ===\n"
     "CFG main: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 3 → 3, переменных 2 → 2, цветов 1 → 1\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 0; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
     "  после: main() = 7\n"},
    {"флаг -fno-dce: свёртка без удаления", "main() returns r:int { r = 1 + 2 * 3; }", "main", "dce",
     "function main() returns (r:int)\n"
     "  t1 := 6\n"
     "  r := 7\n"
     "  return 7\n"
     "=== CFG ===\n"
     "CFG main: 1 блоков\n"
     "  B0 -> выход\n"
     "Метрики: инструкций 3 → 3, переменных 2 → 2, цветов 1 → 1\n"
     "Вклад оптимизаций (инструкций): константы, копии и упрощения — переписано 3; CSE — заменено 0; DCE — удалено 0; недостижимые блоки и переходы — удалено 0\n"
     "  после: main() = 7\n"},
};

static const char *const OPTNAME[] = {"const", "cse", "dce", "unreach"}; /* имена флагов -f… */
static bool *const FLAG[] = {&opt_const, &opt_cse, &opt_dce, &opt_unreach};

/* Отчёт по программе (с запуском run) пишется в память all; возвращает run_ok. */
static bool capture(const char *src, const char *run, char *all, size_t cap) {
    FILE *f = fmemopen(all, cap, "w"), *saved = out;
    out = f;
    run_spec = run;
    compile(src, strlen(src), true);
    run_spec = NULL;
    out = saved;
    fclose(f);
    return run_ok;
}

/* Кусок отчёта от строки begin (не включая) до end → out (не более cap знаков). */
static void section(const char *all, const char *begin, const char *end, char *out, size_t cap) {
    char *p = strstr(all, begin);
    char *q;
    p += strlen(begin);
    q = strstr(p, end);
    snprintf(out, cap, "%.*s", (int)(q - p), p);
}

/* Проверка раскраски всех функций модуля: у каждого ребра графа конфликтов концы разного цвета. */
static bool coloring_ok(void) {
    for (int f = 0; f < nfn; f++) {
        analyze_fn(f);
        for (int x = 0; x < fns[f].nv; x++)
            for (int y = 0; y < fns[f].nv; y++)
                if (SHAS(adj[x], y) && color[x] == color[y]) return false;
    }
    return true;
}

/* Прогон тестов IR: сравниваются оптимизированный IR, CFG, метрики и результат «после»;
   проверяются корректность раскраски и совпадение «до/после». */
static int test_ir(void) {
    int n = sizeof IRT / sizeof *IRT, failed = 0;
    static char got[8192], all[1 << 16];
    for (int i = 0; i < n; i++) {
        char off[64], line[4096], *s;
        bool save[4], ok;
        int k;
        for (k = 0; k < 4; k++) { save[k] = *FLAG[k]; *FLAG[k] = true; }
        for (s = strtok(strcpy(off, IRT[i].off), ","); s; s = strtok(NULL, ",")) { /* выключить перечисленные */
            for (k = 0; k < 4 && strcmp(s, OPTNAME[k]); k++);
            if (k < 4) *FLAG[k] = false;
        }
        ok = capture(IRT[i].src, IRT[i].run, all, sizeof all);
        section(all, "=== IR после оптимизаций ===\n", "=== Граф конфликтов ", got, sizeof got); /* IR и CFG */
        section(all, "\n  после: ", "\n", line, sizeof line);
        snprintf(got + strlen(got), sizeof got - strlen(got), "  после: %s\n", line);
        for (k = 0; k < 4; k++) *FLAG[k] = save[k];
        ok = ok && coloring_ok() && !strcmp(got, IRT[i].want);
        failed += !ok;
        printf("[%s] %s\n", ok ? "PASS" : "FAIL", IRT[i].name);
        if (!ok) printf("  получено:\n%s  ожидалось:\n%s", got, IRT[i].want);
    }
    printf("Пройдено тестов IR: %d/%d\n", n - failed, n);
    return failed;
}

/* Файлы проекта: ожидание по имени — good_* без ошибок, bad_missing_* — синтаксис, прочие bad_* и
   good_while_nested (пишет в параметр) — семантика; для корректных — исполнение до/после должно совпасть. */
static int test_examples(int n, char **paths) {
    static char text[1 << 20];
    int failed = 0;
    for (int i = 0; i < n; i++) {
        FILE *f = fopen(paths[i], "rb");
        int kind, want;
        bool ok;
        if (!f) { perror(paths[i]); failed++; continue; }
        size_t len = fread(text, 1, sizeof text, f);
        fclose(f);
        printf("=== %s ===\n", paths[i]);
        kind = compile(text, len, !quiet);
        want = strstr(paths[i], "bad_missing_") ? 1
             : strstr(paths[i], "bad_") || strstr(paths[i], "good_while_nested") ? 2 : 0;
        bool col = coloring_ok(); /* для файлов с ошибками функций нет — проверка тривиально верна */
        ok = kind == want && run_ok && col;
        failed += !ok;
        printf("[%s] %s: %s\n", ok ? "PASS" : "FAIL", paths[i],
               kind == 1 ? "синтаксические ошибки" : kind == 2 ? "семантические ошибки"
                          : !col ? "некорректная раскраска графа конфликтов"
                          : run_ok ? "IR построен, исполнение до/после совпадает" : "РАСХОЖДЕНИЕ исполнения до/после");
    }
    if (n) printf("Файлов с ожидаемым результатом: %d/%d\n", n - failed, n);
    return failed;
}

#ifndef FUNNY_LIB /* при сборке как библиотеки (проект: Go + cgo) main не нужен — доступ через API проекта */

/* Прогон: тесты HW2 и HW3 (база), тесты IR, затем файлы. Опции:
   -O0/-O1 — все оптимизации выключены/включены (по умолчанию включены); -fconst, -fcse, -fdce, -funreach
   и -fno-… — по одной; -r K — лимит регистров (раскраска свыше K — spill); --dot — CFG и граф конфликтов
   в DOT; --ast — аннотированный AST; -q — без отчёта по файлам; --run имя аргументы… — исполнить функцию. */
int main(int argc, char **argv) {
    static char *files[256], spec[1024];
    int nfiles = 0, failed, i, k;
    out = stdout;
    opt_const = opt_cse = opt_dce = opt_unreach = true;
    failed = test_ast();
    printf("\n");
    failed += test_sem();
    printf("\n");
    failed += test_ir();
    printf("\n");
    for (i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--run")) { /* остальное — имя функции и аргументы */
            while (++i < argc) strcat(strcat(spec, *spec ? " " : ""), argv[i]);
            run_spec = spec;
            break;
        }
        if (!strncmp(argv[i], "-f", 2)) {
            bool on = argv[i][2] != 'n'; /* -fcse либо -fno-cse */
            for (k = 0; k < 4 && strcmp(argv[i] + (on ? 2 : 5), OPTNAME[k]); k++);
            if (k < 4) *FLAG[k] = on;
            else fprintf(stderr, "неизвестная опция %s\n", argv[i]);
        } else if (!strcmp(argv[i], "-O0") || !strcmp(argv[i], "-O1"))
            for (k = 0; k < 4; k++) *FLAG[k] = argv[i][2] == '1';
        else if (!strcmp(argv[i], "--dot")) dot = true;
        else if (!strcmp(argv[i], "--ast")) show_ast = true;
        else if (!strcmp(argv[i], "-q")) quiet = true;
        else if (!strcmp(argv[i], "-r")) nreg = atoi(argv[++i]);
        else files[nfiles++] = argv[i];
    }
    failed += test_examples(nfiles, files);
    return failed ? 1 : 0;
}
#endif
