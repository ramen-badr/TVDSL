/* Проект. Компилятор Funny в байт-код JVM (funnyc).
   Front-end — домашние работы HW1–HW4, подключённые целиком: HW1 — таблица лексера (dfa.h),
   HW2 — лексер и парсер, HW3 — проверка типов, HW4 — IR, оптимизации и интерпретатор.
   Back-end — этот файл: кодогенерация IR → Jasmin, собственный ассемблер Jasmin → class-файл,
   запуск на JVM, тесты и два бонуса (проверки assert/assume во время выполнения, POJO-кортежи).
   Каждая часть — отдельная секция; над каждой функцией — комментарий. */
#include "../HW04/hw04.c" /* FUNNY_LIB задаётся в Makefile: main из hw04.c не компилируется */

#include <errno.h>
#include <fcntl.h>
#include <glob.h>
#include <poll.h>
#include <signal.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define P_EXAMPLES "../../project/examples"                 /* примеры курса (для тестов) */
#define P_RUNTIME "../../project/runtime/funny-runtime.jar" /* рантайм ImmutableIntArray (для тестов) */

/* ===================== Общие средства ===================== */

/* Выделяет память; при нехватке завершает программу. */
static void *xalloc(size_t n) {
    void *p = malloc(n);
    if (!p) {
        fprintf(stderr, "funnyc: нехватка памяти\n");
        exit(1);
    }
    return p;
}

/* Изменяет размер выделенной памяти; при нехватке завершает программу. */
static void *xrealloc(void *p, size_t n) {
    p = realloc(p, n);
    if (!p) {
        fprintf(stderr, "funnyc: нехватка памяти\n");
        exit(1);
    }
    return p;
}

/* Соединяет пути через '/'; результат — новая строка. */
static char *path_join(const char *a, const char *b) {
    char *s = xalloc(strlen(a) + strlen(b) + 2);
    sprintf(s, "%s/%s", a, b);
    return s;
}

/* Каталог файла (всё до последнего '/') или "."; результат в buf. */
static const char *dir_name(const char *path, char *buf, size_t cap) {
    const char *slash = strrchr(path, '/');
    if (!slash) return strcpy(buf, ".");
    snprintf(buf, cap, "%.*s", slash == path ? 1 : (int)(slash - path), path);
    return buf;
}

/* Читает файл целиком; возвращает строку с завершающим нулём или NULL. */
static char *read_file(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    size_t n = 0, cap = 0;
    char *s = NULL;
    if (!f) return NULL;
    for (;;) {
        if (n + 65536 + 1 > cap) s = xrealloc(s, cap = cap ? cap * 2 : 1 << 17);
        size_t k = fread(s + n, 1, 65536, f);
        n += k;
        if (!k) break;
    }
    fclose(f);
    s[n] = 0;
    *len = n;
    return s;
}

/* Записывает файл; 0 — успех. */
static int write_file(const char *path, const void *data, size_t len) {
    FILE *f = fopen(path, "wb");
    if (!f) return -1;
    int bad = fwrite(data, 1, len, f) != len;
    return fclose(f) || bad ? -1 : 0;
}

/* ===================== Компиляция модуля: front-end HW3 → IR и оптимизации HW4 ===================== */

static char diag[1 << 16]; /* диагностика последней компиляции */
static void rt_begin_module(void);
static int rt_on;                                   /* бонус: флаг --runtime-asserts */
static void rt_gen_check(Node *stmt);               /* бонус: точка расширения gen_check из hw04.c */

/* Разбор, проверка типов, генерация IR и оптимизации (opts = 0 — без них).
   Возвращает 0 — успех, 1 — синтаксическая ошибка, 2 — семантическая; текст — в diag. */
static int compile_module(const char *src, size_t len, int opts) {
    FILE *f = fmemopen(diag, sizeof diag, "w"), *saved = out;
    Node *m;
    int kind;
    out = f;
    opt_const = opt_cse = opt_dce = opts != 0;
    opt_unreach = opts != 0 && !rt_on; /* чистка переходов убирает «goto L» перед «L:» и саму метку L,
                                          а метка нарушения проверки других переходов не имеет */
    m = front(src, len, &kind);
    out = saved;
    fclose(f);
    if (kind) return kind;
    nins = nopool = nfn = nkonst = 0;
    vsp = 0;
    memset(nops, 0, sizeof nops);
    rt_begin_module();
    gen_module(m);
    for (int fi = 0; fi < nfn; fi++)
        if (opts) { cf = fi; optimize(); }
    return 0;
}

/* ===================== Кодогенерация: IR → текст Jasmin ===================== */

#define J_ARR "LImmutableIntArray;"   /* тип int[] в дескрипторах JVM */
#define J_RUNTIME "ImmutableIntArray" /* класс рантайма из funny-runtime.jar */

static int pojo; /* бонус: кортежи возвратов — POJO-классы вместо int[] / Object[] */

/* Аргумент вызова для точки входа: число (n = 1) или массив чисел (arr = 1). */
typedef struct { int arr, n, v[64]; } RunArg;

/* Вызов, который выполняет main сгенерированного класса. */
typedef struct { int fi, nargs; RunArg args[8]; } RunCall;

/* Состояние кодогенерации одной функции. */
typedef struct { FILE *out; const char *cls; IFn *f; int nlab; } Gen;

static void rt_throw(Gen *g, int lab); /* бонус: код броска исключения для метки нарушения проверки */

/* Строка инструкции с отступом. */
static void jl(Gen *g, const char *fmt, ...) {
    va_list ap;
    fputs("    ", g->out);
    va_start(ap, fmt);
    vfprintf(g->out, fmt, ap);
    va_end(ap);
    fputc('\n', g->out);
}

/* Метка. */
static void jlabel(Gen *g, const char *name) { fprintf(g->out, "%s:\n", name); }

/* Загрузка операнда IR на стек: константа либо переменная (число или ссылка на массив). */
static void jload(Gen *g, int x) {
    char o[NAMSZ];
    if (x < 0) jl(g, "ldc %s", oname(x, o));
    else jl(g, "%s %d", g->f->va[x] ? "aload" : "iload", x);
}

/* Запись вершины стека в переменную. */
static void jstore(Gen *g, int x) { jl(g, "%s %d", g->f->va[x] ? "astore" : "istore", x); }

/* Дескриптор типа значения: int или int[]. */
static const char *jtype(int arr) { return arr ? J_ARR : "I"; }

/* Дескрипторы типов переменных v0..v0+n-1 подряд: «IILImmutableIntArray;». */
static const char *jtypes(IFn *f, int v0, int n, char *buf) {
    buf[0] = 0;
    for (int k = 0; k < n; k++) strcat(buf, jtype(f->va[v0 + k]));
    return buf;
}

/* Дескриптор параметров метода: «(IILImmutableIntArray;)». */
static const char *jparams(IFn *f, char *buf) {
    char t[512];
    sprintf(buf, "(%s)", jtypes(f, 0, f->npar, t));
    return buf;
}

/* Кортеж возвратов содержит массив. */
static int jtuple_arr(IFn *f) {
    for (int k = 0; k < f->nret; k++)
        if (f->va[f->npar + k]) return 1;
    return 0;
}

/* Имя POJO-класса кортежа функции (бонус): «Result$имя»; «$» не встречается в именах Funny. */
static const char *jpojo_name(IFn *f, char *buf) {
    sprintf(buf, "Result$%s", f->decl->str);
    return buf;
}

/* Дескриптор возврата метода: одно значение — его тип; кортеж — массив фиксированной длины
   (int[], а если среди возвратов есть массив — Object[]) либо, в режиме POJO, класс кортежа. */
static const char *jret(IFn *f, char *buf) {
    char name[128];
    if (f->nret == 1) return strcpy(buf, jtype(f->va[f->npar]));
    if (pojo) {
        sprintf(buf, "L%s;", jpojo_name(f, name));
        return buf;
    }
    return strcpy(buf, jtuple_arr(f) ? "[Ljava/lang/Object;" : "[I");
}

/* IR-операция → инструкция JVM; для сравнения — «if_icmp…» (iscmp = 1). */
static const char *jvm_op(const char *op, int *iscmp) {
    static const char *const ir[] = {"+", "-", "*", "/", "<", "<=", ">", ">=", "==", "!=", NULL};
    static const char *const jvm[] = {"iadd", "isub", "imul", "idiv", "if_icmplt", "if_icmple",
                                      "if_icmpgt", "if_icmpge", "if_icmpeq", "if_icmpne"};
    for (int k = 0; ir[k]; k++)
        if (!strcmp(op, ir[k])) { *iscmp = k >= 4; return jvm[k]; }
    return NULL;
}

/* Вызов: аргументы слева направо, invokestatic, затем один результат — в переменную,
   кортеж — распаковка по элементам. */
static void jcall(Gen *g, Ins *p) {
    IFn *c = &fns[ir_find(p->fn)];
    char pd[512], rd[512], name[128];
    int t = g->f->nv; /* слот для кортежа — первый свободный за переменными функции */
    for (int k = 0; k < p->b; k++) jload(g, p->list[p->n + k]);
    jl(g, "invokestatic %s/%s%s%s", g->cls, c->decl->str, jparams(c, pd), jret(c, rd));
    if (p->n == 1) {
        jstore(g, p->list[0]);
        return;
    }
    jl(g, "astore %d", t);
    for (int k = 0; k < p->n; k++) {
        jl(g, "aload %d", t);
        if (pojo) /* поля POJO-объекта */
            jl(g, "getfield %s/v%d %s", jpojo_name(c, name), k, jtype(c->va[c->npar + k]));
        else if (jtuple_arr(c)) { /* Object[]: элемент приводится к типу переменной (числа упакованы в Integer) */
            jl(g, "ldc %d", k);
            jl(g, "aaload");
            if (g->f->va[p->list[k]]) jl(g, "checkcast " J_RUNTIME);
            else {
                jl(g, "checkcast java/lang/Integer");
                jl(g, "invokevirtual java/lang/Integer/intValue()I");
            }
        } else {
            jl(g, "ldc %d", k);
            jl(g, "iaload");
        }
        jstore(g, p->list[k]);
    }
}

/* Возврат: одно значение — ireturn/areturn; кортеж — массив в порядке returns либо POJO-объект. */
static void jret_ins(Gen *g, Ins *p) {
    IFn *f = g->f;
    char name[128], t[512];
    if (f->nret == 1) {
        jload(g, p->list[0]);
        jl(g, "%s", f->va[f->npar] ? "areturn" : "ireturn");
        return;
    }
    if (pojo) { /* new Result$f; dup; значения возвратов; конструктор; areturn */
        jl(g, "new %s", jpojo_name(f, name));
        jl(g, "dup");
        for (int k = 0; k < f->nret; k++) jload(g, p->list[k]);
        jl(g, "invokespecial %s/<init>(%s)V", name, jtypes(f, f->npar, f->nret, t));
        jl(g, "areturn");
        return;
    }
    int objs = jtuple_arr(f), slot = f->nv;
    jl(g, "ldc %d", f->nret);
    jl(g, "%s", objs ? "anewarray java/lang/Object" : "newarray int");
    jl(g, "astore %d", slot);
    for (int k = 0; k < f->nret; k++) {
        int v = p->list[k];
        jl(g, "aload %d", slot);
        jl(g, "ldc %d", k);
        jload(g, v);
        if (objs && !f->va[v]) jl(g, "invokestatic java/lang/Integer/valueOf(I)Ljava/lang/Integer;");
        jl(g, "%s", objs ? "aastore" : "iastore");
    }
    jl(g, "aload %d", slot);
    jl(g, "areturn");
}

/* Одна инструкция IR. Метки IR — L<n>, метки сравнений — C<n>t / C<n>e (не пересекаются). */
static void jins(Gen *g, Ins *p) {
    char t[32], e[32];
    switch (p->kind) {
    case I_LAB:
        sprintf(t, "L%d", p->lab);
        jlabel(g, t);
        rt_throw(g, p->lab); /* бросок после метки: переход на неё должен попадать в проверку */
        break;
    case I_COPY:
        jload(g, p->a);
        jstore(g, p->dst);
        break;
    case I_BIN: {
        int iscmp = 0;
        const char *op = jvm_op(p->op, &iscmp);
        jload(g, p->a);
        jload(g, p->b);
        if (!iscmp) jl(g, "%s", op);
        else { /* сравнение: истина — 1, ложь — 0 */
            sprintf(t, "C%dt", g->nlab);
            sprintf(e, "C%de", g->nlab);
            g->nlab++;
            jl(g, "%s %s", op, t);
            jl(g, "ldc 0");
            jl(g, "goto %s", e);
            jlabel(g, t);
            jl(g, "ldc 1");
            jlabel(g, e);
        }
        jstore(g, p->dst);
        break;
    }
    case I_UN:
        jload(g, p->a);
        jl(g, "%s", p->op[0] == '-' ? "ineg" : "invokevirtual " J_RUNTIME "/length()I");
        jstore(g, p->dst);
        break;
    case I_LOAD: /* чтение a[i]: за границами JVM бросит ArrayIndexOutOfBoundsException */
        jload(g, p->a);
        jload(g, p->b);
        jl(g, "invokevirtual " J_RUNTIME "/get(I)I");
        jstore(g, p->dst);
        break;
    case I_UPD: /* a[i] = v → a = a.with(i, v): новое значение, отрицательный индекс — исключение */
        jload(g, p->a);
        jload(g, p->b);
        jload(g, p->c);
        jl(g, "invokevirtual " J_RUNTIME "/with(II)" J_ARR);
        jstore(g, p->dst);
        break;
    case I_IF:
        jload(g, p->a);
        jl(g, "ifne L%d", p->lab);
        break;
    case I_GOTO:
        jl(g, "goto L%d", p->lab);
        break;
    case I_CALL:
        jcall(g, p);
        break;
    case I_RET:
        jret_ins(g, p);
        break;
    }
}

/* Метод JVM для функции Funny: public static с тем же именем. При входе локальные и возвращаемые
   переменные int[] содержат пустой массив, а числа — 0: верификатор JVM не разрешает читать
   неинициализированную переменную, в Funny же её значение до первого присваивания не определено. */
static void jfunction(FILE *out, const char *cls, int fi) {
    Gen g = {out, cls, &fns[fi], 0};
    char pd[512], rd[512];
    int empty = -1, last = I_NONE;
    fprintf(out, ".method public static %s%s%s\n", g.f->decl->str, jparams(g.f, pd), jret(g.f, rd));
    jl(&g, ".limit stack 64");
    jl(&g, ".limit locals %d", g.f->nv + 1);
    for (int v = g.f->npar; v < g.f->nv; v++) {
        if (!g.f->va[v]) {
            jl(&g, "ldc 0");
            jl(&g, "istore %d", v);
            continue;
        }
        if (empty < 0) { /* пустой массив создается один раз и разделяется: он неизменяем */
            jl(&g, "ldc 0");
            jl(&g, "newarray int");
            jl(&g, "invokestatic " J_RUNTIME "/of([I)" J_ARR);
            empty = v;
        } else jl(&g, "aload %d", empty);
        jl(&g, "astore %d", v);
    }
    for (int i = g.f->ib; i < g.f->ie; i++)
        if (ins[i].kind != I_NONE) { last = ins[i].kind; jins(&g, &ins[i]); }
    if (last != I_RET) jl(&g, "return"); /* из последнего блока нельзя упасть за конец кода */
    fputs(".end method\n\n", out);
}

/* Метод печати результата в том же формате, что дает интерпретатор HW4: число, кортеж возвратов
   («1, 2»), массив Funny («[1, 2]»). Значения массивов Funny — всегда ImmutableIntArray, голый
   int[] встречается только у кортежа возвратов из чисел. Имя с «$» не совпадает ни с одной
   функцией Funny. Строка с «%s» получает имя класса модуля. */
static const char *const SHOW[] = {
    ".method private static funny$show(Ljava/lang/Object;)Ljava/lang/String;\n",
    "    .limit stack 6\n",
    "    .limit locals 4\n",
    "    aload 0\n",
    "    instanceof java/lang/Integer\n",
    "    ifne Lnum\n",
    "    aload 0\n",
    "    instanceof [I\n",
    "    ifne Lints\n",
    "    aload 0\n",
    "    instanceof " J_RUNTIME "\n",
    "    ifne Luarr\n",
    "    aload 0\n",
    "    checkcast [Ljava/lang/Object;\n",
    "    astore 1\n",
    "    new java/lang/StringBuilder\n",
    "    dup\n",
    "    invokespecial java/lang/StringBuilder/<init>()V\n",
    "    astore 2\n",
    "    ldc 0\n",
    "    istore 3\n",
    "L0: iload 3\n",
    "    aload 1\n",
    "    arraylength\n",
    "    if_icmpge L1\n",
    "    iload 3\n",
    "    ifeq L2\n",
    "    aload 2\n",
    "    ldc \", \"\n",
    "    invokevirtual java/lang/StringBuilder/append(Ljava/lang/String;)Ljava/lang/StringBuilder;\n",
    "    pop\n",
    "L2: aload 2\n",
    "    aload 1\n",
    "    iload 3\n",
    "    aaload\n",
    "    invokestatic %s/funny$show(Ljava/lang/Object;)Ljava/lang/String;\n",
    "    invokevirtual java/lang/StringBuilder/append(Ljava/lang/String;)Ljava/lang/StringBuilder;\n",
    "    pop\n",
    "    iinc 3 1\n",
    "    goto L0\n",
    "L1: aload 2\n",
    "    invokevirtual java/lang/StringBuilder/toString()Ljava/lang/String;\n",
    "    areturn\n",
    "Lnum:\n",
    "    aload 0\n",
    "    checkcast java/lang/Integer\n",
    "    invokevirtual java/lang/Object/toString()Ljava/lang/String;\n",
    "    areturn\n",
    "Lints:\n",
    "    aload 0\n",
    "    checkcast [I\n",
    "    astore 1\n",
    "    new java/lang/StringBuilder\n",
    "    dup\n",
    "    invokespecial java/lang/StringBuilder/<init>()V\n",
    "    astore 2\n",
    "    ldc 0\n",
    "    istore 3\n",
    "L6: iload 3\n",
    "    aload 1\n",
    "    arraylength\n",
    "    if_icmpge L7\n",
    "    iload 3\n",
    "    ifeq L8\n",
    "    aload 2\n",
    "    ldc \", \"\n",
    "    invokevirtual java/lang/StringBuilder/append(Ljava/lang/String;)Ljava/lang/StringBuilder;\n",
    "    pop\n",
    "L8: aload 2\n",
    "    aload 1\n",
    "    iload 3\n",
    "    iaload\n",
    "    invokevirtual java/lang/StringBuilder/append(I)Ljava/lang/StringBuilder;\n",
    "    pop\n",
    "    iinc 3 1\n",
    "    goto L6\n",
    "L7: aload 2\n",
    "    invokevirtual java/lang/StringBuilder/toString()Ljava/lang/String;\n",
    "    areturn\n",
    "Luarr:\n",
    "    aload 0\n",
    "    checkcast " J_RUNTIME "\n",
    "    astore 1\n",
    "    new java/lang/StringBuilder\n",
    "    dup\n",
    "    invokespecial java/lang/StringBuilder/<init>()V\n",
    "    astore 2\n",
    "    aload 2\n",
    "    ldc \"[\"\n",
    "    invokevirtual java/lang/StringBuilder/append(Ljava/lang/String;)Ljava/lang/StringBuilder;\n",
    "    pop\n",
    "    ldc 0\n",
    "    istore 3\n",
    "L3: iload 3\n",
    "    aload 1\n",
    "    invokevirtual " J_RUNTIME "/length()I\n",
    "    if_icmpge L4\n",
    "    iload 3\n",
    "    ifeq L5\n",
    "    aload 2\n",
    "    ldc \", \"\n",
    "    invokevirtual java/lang/StringBuilder/append(Ljava/lang/String;)Ljava/lang/StringBuilder;\n",
    "    pop\n",
    "L5: aload 2\n",
    "    aload 1\n",
    "    iload 3\n",
    "    invokevirtual " J_RUNTIME "/get(I)I\n",
    "    invokevirtual java/lang/StringBuilder/append(I)Ljava/lang/StringBuilder;\n",
    "    pop\n",
    "    iinc 3 1\n",
    "    goto L3\n",
    "L4: aload 2\n",
    "    ldc \"]\"\n",
    "    invokevirtual java/lang/StringBuilder/append(Ljava/lang/String;)Ljava/lang/StringBuilder;\n",
    "    pop\n",
    "    aload 2\n",
    "    invokevirtual java/lang/StringBuilder/toString()Ljava/lang/String;\n",
    "    areturn\n",
    ".end method\n\n",
    NULL};

/* Точка входа: вызывает функцию с заданными аргументами и печатает результат либо объясняет,
   что запускать нечего. */
static void jmain(FILE *out, const char *cls, RunCall *rc) {
    Gen g = {out, cls, rc ? &fns[rc->fi] : NULL, 0};
    char pd[512], rd[512], name[128];
    IFn *f = g.f;
    fputs(".method public static main([Ljava/lang/String;)V\n    .limit stack 24\n    .limit locals 4\n", out);
    if (!rc) {
        jl(&g, "getstatic java/lang/System/out Ljava/io/PrintStream;");
        jl(&g, "ldc \"no main() without parameters; run: funnyc file.funny --run name args\"");
        jl(&g, "invokevirtual java/io/PrintStream/println(Ljava/lang/String;)V");
        fputs("    return\n.end method\n", out);
        return;
    }
    int tuple = pojo && f->nret > 1;
    if (!tuple) jl(&g, "getstatic java/lang/System/out Ljava/io/PrintStream;"); // под аргументами вызова
    for (int k = 0; k < rc->nargs; k++) {
        RunArg *a = &rc->args[k];
        if (!a->arr) {
            jl(&g, "ldc %d", a->v[0]);
            continue;
        }
        jl(&g, "ldc %d", a->n); /* массив-аргумент: int[] → ImmutableIntArray.of(...) */
        jl(&g, "newarray int");
        jl(&g, "astore 1");
        for (int i = 0; i < a->n; i++) {
            jl(&g, "aload 1");
            jl(&g, "ldc %d", i);
            jl(&g, "ldc %d", a->v[i]);
            jl(&g, "iastore");
        }
        jl(&g, "aload 1");
        jl(&g, "invokestatic " J_RUNTIME "/of([I)" J_ARR);
    }
    jl(&g, "invokestatic %s/%s%s%s", cls, f->decl->str, jparams(f, pd), jret(f, rd));
    if (tuple) { /* POJO-кортеж печатается по полям, через общий метод печати */
        jl(&g, "astore 2");
        for (int k = 0; k < f->nret; k++) {
            if (k) {
                jl(&g, "getstatic java/lang/System/out Ljava/io/PrintStream;");
                jl(&g, "ldc \", \"");
                jl(&g, "invokevirtual java/io/PrintStream/print(Ljava/lang/String;)V");
            }
            jl(&g, "getstatic java/lang/System/out Ljava/io/PrintStream;");
            jl(&g, "aload 2");
            jl(&g, "getfield %s/v%d %s", jpojo_name(f, name), k, jtype(f->va[f->npar + k]));
            if (!f->va[f->npar + k]) jl(&g, "invokestatic java/lang/Integer/valueOf(I)Ljava/lang/Integer;");
            jl(&g, "invokestatic %s/funny$show(Ljava/lang/Object;)Ljava/lang/String;", cls);
            jl(&g, "invokevirtual java/io/PrintStream/print(Ljava/lang/String;)V");
        }
        jl(&g, "getstatic java/lang/System/out Ljava/io/PrintStream;");
        jl(&g, "invokevirtual java/io/PrintStream/println()V");
    } else {
        if (f->nret == 1 && !f->va[f->npar]) jl(&g, "invokestatic java/lang/Integer/valueOf(I)Ljava/lang/Integer;");
        jl(&g, "invokestatic %s/funny$show(Ljava/lang/Object;)Ljava/lang/String;", cls);
        jl(&g, "invokevirtual java/io/PrintStream/println(Ljava/lang/String;)V");
    }
    fputs("    return\n.end method\n", out);
}

/* Печатает метод funny$show в класс cls (строки берутся из SHOW). */
static void jshow(FILE *out, const char *cls) {
    for (int k = 0; SHOW[k]; k++) {
        if (strstr(SHOW[k], "%s")) fprintf(out, SHOW[k], cls);
        else fputs(SHOW[k], out);
    }
}

/* Модуль Funny → текст на ассемблере Jasmin: один public final класс, по public static методу на
   функцию, метод печати и точка входа main. Возвращает текст в новой строке. */
static char *gen_jasmin(const char *cls, RunCall *rc) {
    char *buf = NULL;
    size_t len = 0;
    FILE *out = open_memstream(&buf, &len);
    fprintf(out, "; Сгенерировано компилятором Funny -> JVM (funnyc); исходник для ассемблера Jasmin.\n"
                ".source funny\n.class public final %s\n.super java/lang/Object\n\n", cls);
    for (int fi = 0; fi < nfn; fi++) jfunction(out, cls, fi);
    jshow(out, cls);
    jmain(out, cls, rc);
    fclose(out);
    return buf;
}

/* POJO-класс кортежа функции (бонус): public final с полями v0..vk и конструктором.
   Возвращает текст Jasmin в новой строке. */
static char *gen_pojo(int fi) {
    IFn *f = &fns[fi];
    char *buf = NULL;
    size_t len = 0;
    char name[128], t[512];
    FILE *out = open_memstream(&buf, &len);
    jpojo_name(f, name);
    fprintf(out, "; POJO-кортеж возвратов функции %s.\n.class public final %s\n.super java/lang/Object\n\n",
            f->decl->str, name);
    for (int k = 0; k < f->nret; k++) fprintf(out, ".field public v%d %s\n", k, jtype(f->va[f->npar + k]));
    fprintf(out, "\n.method public <init>(%s)V\n    .limit stack 4\n    .limit locals %d\n",
            jtypes(f, f->npar, f->nret, t), f->nret + 1);
    fputs("    aload 0\n    invokespecial java/lang/Object/<init>()V\n", out);
    for (int k = 0; k < f->nret; k++)
        fprintf(out, "    aload 0\n    %s %d\n    putfield %s/v%d %s\n", f->va[f->npar + k] ? "aload" : "iload",
                k + 1, name, k, jtype(f->va[f->npar + k]));
    fputs("    return\n.end method\n", out);
    fclose(out);
    return buf;
}
/* ===================== Ассемблер: текст Jasmin → class-файл JVM ===================== */

/* Буфер байтов с ростом. */
typedef struct { unsigned char *p; size_t n, cap; } Buf;

/* Добавляет байты в конец буфера. */
static void bput(Buf *b, const void *p, size_t n) {
    if (b->n + n > b->cap) {
        b->cap = b->cap ? b->cap : 4096;
        while (b->n + n > b->cap) b->cap *= 2;
        b->p = xrealloc(b->p, b->cap);
    }
    memcpy(b->p + b->n, p, n);
    b->n += n;
}

/* Число big-endian на 1, 2 или 4 байта. */
static void bint(Buf *b, unsigned v, int bytes) {
    for (int k = bytes; k--;) bput(b, &(unsigned char){(v >> (8 * k)) & 0xff}, 1);
}

/* Запись константного пула: тег; s — строка (Utf8 и ее производные); v — целое; a, b — ссылки. */
typedef struct { int tag; char *s; int32_t v; int a, b; } CpEnt;
static CpEnt cpent[65536];
static int ncp;

/* Добавляет запись, если такой еще не было; возвращает её индекс. */
static int cp_put(int tag, const char *s, int32_t v, int a, int b) {
    for (int i = 0; i < ncp; i++)
        if (cpent[i].tag == tag && cpent[i].v == v && cpent[i].a == a && cpent[i].b == b
            && ((!cpent[i].s && !s) || (cpent[i].s && s && !strcmp(cpent[i].s, s)))) return i + 1;
    cpent[ncp++] = (CpEnt){tag, s ? strcpy(xalloc(strlen(s) + 1), s) : NULL, v, a, b};
    return ncp;
}

static int cp_utf8(const char *s) { return cp_put(1, s, 0, 0, 0); }
static int cp_int(int32_t v) { return cp_put(3, NULL, v, 0, 0); }
static int cp_str(const char *s) { return cp_put(8, s, 0, cp_utf8(s), 0); }
static int cp_class(const char *name) { return cp_put(7, name, 0, cp_utf8(name), 0); }

/* Имя и дескриптор члена класса (тег 12). */
static int cp_nat(const char *name, const char *desc) { return cp_put(12, name, 0, cp_utf8(name), cp_utf8(desc)); }

/* Ссылка на член класса: 9 — поле, 10 — метод; «Owner/name(дескриптор)возврат». */
static int cp_member(int tag, const char *owner, const char *name, const char *desc) {
    char key[512];
    snprintf(key, sizeof key, "%s/%s%s", owner, name, desc);
    return cp_put(tag, key, 0, cp_class(owner), cp_nat(name, desc));
}

/* Записывает константный пул в буфер class-файла. */
static void cp_write(Buf *b) {
    bint(b, ncp + 1, 2);
    for (int i = 0; i < ncp; i++) {
        CpEnt *e = &cpent[i];
        bint(b, e->tag, 1);
        if (e->tag == 1) {
            bint(b, strlen(e->s), 2);
            bput(b, e->s, strlen(e->s));
        } else if (e->tag == 3) bint(b, (uint32_t)e->v, 4);
        else {
            bint(b, e->a, 2);
            if (e->tag == 12 || e->tag >= 9) bint(b, e->b, 2);
        }
    }
}

/* Таблица «мнемоника → код операции». */
typedef struct { const char *name; int op; } Op;
static const Op SIMPLE[] = {{"nop", 0x00}, {"aconst_null", 0x01}, {"iaload", 0x2e}, {"aaload", 0x32},
    {"iastore", 0x4f}, {"aastore", 0x53}, {"pop", 0x57}, {"dup", 0x59}, {"swap", 0x5f}, {"iadd", 0x60},
    {"isub", 0x64}, {"imul", 0x68}, {"idiv", 0x6c}, {"ineg", 0x74}, {"ireturn", 0xac}, {"areturn", 0xb0},
    {"return", 0xb1}, {"arraylength", 0xbe}, {"athrow", 0xbf}};
static const Op BRANCH[] = {{"ifeq", 0x99}, {"ifne", 0x9a}, {"iflt", 0x9b}, {"ifge", 0x9c}, {"ifgt", 0x9d},
    {"ifle", 0x9e}, {"if_icmpeq", 0x9f}, {"if_icmpne", 0xa0}, {"if_icmplt", 0xa1}, {"if_icmpge", 0xa2},
    {"if_icmpgt", 0xa3}, {"if_icmple", 0xa4}, {"ifnull", 0xc6}, {"ifnonnull", 0xc7}};
/* Работа с переменной: VAROP0[k] — код краткой формы _0 (для номеров 0..3) в том же порядке. */
static const Op VAROPS[] = {{"iload", 0x15}, {"aload", 0x19}, {"istore", 0x36}, {"astore", 0x3a}};
static const unsigned char VAROP0[] = {0x1a, 0x2a, 0x3b, 0x4b};
static const Op CPOPS[] = {{"invokevirtual", 0xb6}, {"invokespecial", 0xb7}, {"invokestatic", 0xb8},
    {"getstatic", 0xb2}, {"putstatic", 0xb3}, {"getfield", 0xb4}, {"putfield", 0xb5}, {"checkcast", 0xc0},
    {"anewarray", 0xbd}, {"instanceof", 0xc1}, {"new", 0xbb}};
static const Op NEWARRAY[] = {{"boolean", 4}, {"char", 5}, {"float", 6}, {"double", 7}, {"byte", 8},
    {"short", 9}, {"int", 10}, {"long", 11}};
static const Op ACCESS[] = {{"public", 0x0001}, {"private", 0x0002}, {"protected", 0x0004},
    {"static", 0x0008}, {"final", 0x0010}};
#define NELEM(a) (int)(sizeof a / sizeof *a)

/* Ищет слово в таблице; возвращает индекс или -1. */
static int op_index(const Op *t, int n, const char *name) {
    for (int k = 0; k < n; k++)
        if (!strcmp(t[k].name, name)) return k;
    return -1;
}

/* Сумма флагов доступа по словам-модификаторам. */
static int access_of(char **tok, int n) {
    int a = 0;
    for (int k = 0; k < n; k++) {
        int j = op_index(ACCESS, NELEM(ACCESS), tok[k]);
        if (j >= 0) a |= ACCESS[j].op;
    }
    return a;
}

/* Инструкция после разбора строки Jasmin: мнемоника и до двух операндов. */
typedef struct { char mn[32], x[256], y[128]; } Bc;
static Bc bcode[1 << 16];
static int nbcode;

/* Метка → номер следующей инструкции. */
typedef struct { char name[64]; int idx; } AsmLabel;
static AsmLabel alabel[8192];
static int nalabel;

/* Поле класса: флаги доступа, имя, дескриптор. */
typedef struct { int access; char name[64], desc[128]; } Field;
static Field cfields[256];
static int ncfields;

static char asm_err[512]; /* текст последней ошибки ассемблера */
#define ASM_ERR(...) do { snprintf(asm_err, sizeof asm_err, __VA_ARGS__); return -1; } while (0)
#define ASM_ERR_OUT(...) do { snprintf(asm_err, sizeof asm_err, "ассемблер: " __VA_ARGS__); return NULL; } while (0)

/* Разбивает строку на слова по пробелам и табуляциям (изменяет строку). */
static int split_words(char *s, char **tok, int max) {
    int n = 0;
    for (char *p = strtok(s, " \t"); p && n < max; p = strtok(NULL, " \t")) tok[n++] = p;
    return n;
}

/* Длина инструкции в байтах (константы и переменные берутся кратчайшей формой); -1 — ошибка. */
static int ins_size(Bc *b) {
    if (op_index(SIMPLE, NELEM(SIMPLE), b->mn) >= 0) return 1;
    if (op_index(BRANCH, NELEM(BRANCH), b->mn) >= 0) return 3;
    if (!strcmp(b->mn, "goto") || !strcmp(b->mn, "goto_w")) return 5; // goto всегда кодируется широкой формой goto_w
    if (op_index(VAROPS, NELEM(VAROPS), b->mn) >= 0) {
        int n = atoi(b->x);
        if (n < 0 || n > 255) return -1;
        return n <= 3 ? 1 : 2;
    }
    if (!strcmp(b->mn, "ldc")) {
        char *end;
        if (b->x[0] == '"') return 3;
        long v = strtol(b->x, &end, 10);
        if (*end) return -1;
        if (v >= -1 && v <= 5) return 1;
        return v >= -128 && v <= 127 ? 2 : 3;
    }
    if (!strcmp(b->mn, "iinc") || op_index(CPOPS, NELEM(CPOPS), b->mn) >= 0) return 3;
    return !strcmp(b->mn, "newarray") ? 2 : -1;
}

/* Кодирует инструкции метода: первый проход — смещения (по длинам инструкций), второй — байты;
   смещение перехода считается от начала самой инструкции перехода. 0 — успех. */
static int asm_encode(Buf *out) {
    static int off[(1 << 16) + 1];
    for (int i = 0; i < nbcode; i++) {
        int n = ins_size(&bcode[i]);
        if (n < 0) ASM_ERR("неизвестная инструкция или операнд: %s %s", bcode[i].mn, bcode[i].x);
        off[i + 1] = off[i] + n;
    }
    for (int i = 0; i < nbcode; i++) {
        Bc *b = &bcode[i];
        int k = op_index(SIMPLE, NELEM(SIMPLE), b->mn), d, t = -1, j;
        if (k >= 0) { bint(out, SIMPLE[k].op, 1); continue; }
        k = op_index(BRANCH, NELEM(BRANCH), b->mn);
        if (k >= 0 || !strcmp(b->mn, "goto") || !strcmp(b->mn, "goto_w")) { // переход на метку
            for (j = 0; j < nalabel; j++)
                if (!strcmp(alabel[j].name, b->x)) t = off[alabel[j].idx];
            if (t < 0) ASM_ERR("нет метки %s", b->x);
            d = t - off[i];
            if (k < 0) { bint(out, 0xc8, 1); bint(out, (uint32_t)d, 4); } // goto_w
            else if (d < -32768 || d > 32767) ASM_ERR("метод больше 32 КБ: переход на %s не помещается", b->x);
            else { bint(out, BRANCH[k].op, 1); bint(out, d & 0xffff, 2); }
            continue;
        }
        k = op_index(VAROPS, NELEM(VAROPS), b->mn);
        if (k >= 0) {
            d = atoi(b->x);
            if (d <= 3) bint(out, VAROP0[k] + d, 1); // iload_0 … astore_3
            else { bint(out, VAROPS[k].op, 1); bint(out, d, 1); }
            continue;
        }
        if (!strcmp(b->mn, "ldc")) {
            if (b->x[0] == '"') { // строковый литерал
                char s[256];
                snprintf(s, sizeof s, "%s", b->x + 1);
                s[strlen(s) - 1] = 0;
                bint(out, 0x13, 1); // ldc_w
                bint(out, cp_str(s), 2);
                continue;
            }
            long v = strtol(b->x, NULL, 10);
            if (v >= -1 && v <= 5) bint(out, v + 3, 1); // iconst_m1 … iconst_5
            else if (v >= -128 && v <= 127) { bint(out, 0x10, 1); bint(out, (uint8_t)(int8_t)v, 1); } // bipush
            else if (v >= -32768 && v <= 32767) { bint(out, 0x11, 1); bint(out, v & 0xffff, 2); } // sipush
            else { bint(out, 0x13, 1); bint(out, cp_int((int32_t)v), 2); } // ldc_w: целое из пула
            continue;
        }
        if (!strcmp(b->mn, "iinc")) {
            bint(out, 0x84, 1);
            bint(out, atoi(b->x), 1);
            bint(out, (uint8_t)(int8_t)atoi(b->y), 1);
            continue;
        }
        k = op_index(NEWARRAY, NELEM(NEWARRAY), b->x);
        if (!strcmp(b->mn, "newarray")) {
            if (k < 0) ASM_ERR("newarray: неверный тип %s", b->x);
            bint(out, 0xbc, 1);
            bint(out, NEWARRAY[k].op, 1);
            continue;
        }
        k = op_index(CPOPS, NELEM(CPOPS), b->mn);
        if (k >= 0) { // операнд — ссылка на член класса или тип из пула
            char owner[256], name[256], *paren, *slash;
            bint(out, CPOPS[k].op, 1);
            if (!strncmp(b->mn, "invoke", 6)) { // «Owner/name(дескриптор)возврат»
                paren = strchr(b->x, '(');
                if (paren) *paren = 0; /* имя метода заканчивается перед скобкой */
                slash = paren ? strrchr(b->x, '/') : NULL;
                if (!paren || !slash) ASM_ERR("неверная ссылка на метод %s", b->x);
                snprintf(owner, sizeof owner, "%.*s", (int)(slash - b->x), b->x);
                snprintf(name, sizeof name, "%s", slash + 1);
                *paren = '(';
                bint(out, cp_member(10, owner, name, paren), 2);
            } else if (!strncmp(b->mn, "get", 3) || !strncmp(b->mn, "put", 3)) { // «Owner/name дескриптор»
                slash = strrchr(b->x, '/');
                if (!slash) ASM_ERR("неверная ссылка на поле %s", b->x);
                snprintf(owner, sizeof owner, "%.*s", (int)(slash - b->x), b->x);
                bint(out, cp_member(9, owner, slash + 1, b->y), 2);
            } else bint(out, cp_class(b->x), 2);
            continue;
        }
        ASM_ERR("неизвестная инструкция %s", b->mn);
    }
    return 0;
}

/* Добавляет метод в буфер methods: флаги, имя, дескриптор и атрибут Code. */
static void asm_method(Buf *methods, int access, const char *name, const char *desc, int stack, int locals, Buf *code) {
    Buf attr = {0};
    bint(methods, access, 2);
    bint(methods, cp_utf8(name), 2);
    bint(methods, cp_utf8(desc), 2);
    bint(methods, 1, 2); // у метода один атрибут — Code
    bint(methods, cp_utf8("Code"), 2);
    bint(&attr, stack, 2);
    bint(&attr, locals, 2);
    bint(&attr, code->n, 4);
    bput(&attr, code->p, code->n);
    bint(&attr, 0, 2); // exception_table пуст
    bint(&attr, 0, 2); // атрибутов нет
    bint(methods, attr.n, 4);
    bput(methods, attr.p, attr.n);
    free(attr.p);
}

/* Собственный ассемблер: текст на Jasmin (подмножество, которое порождает кодогенератор) →
   class-файл JVM. Версия класса 49.0 (Java 5): такие классы проверяются верификатором выводом
   типов, поэтому таблица кадров StackMapTable не нужна. Возвращает байты class-файла (*len) или
   NULL, а текст ошибки — в asm_err. */
static unsigned char *assemble(const char *src, size_t *len) {
    Buf out = {0}, methods = {0};
    char clsname[256] = "", super[256] = "java/lang/Object", mname[256] = "", mdesc[256] = "";
    int access = 0, stack = 0, locals = 0, nm = 0;
    ncp = ncfields = 0;
    for (const char *p = src; *p;) {
        char buf[1024], *tok[16], *s = buf;
        const char *nl = strchr(p, '\n');
        size_t n = nl ? (size_t)(nl - p) : strlen(p);
        if (n >= sizeof buf) n = sizeof buf - 1;
        memcpy(buf, p, n), buf[n] = 0;
        p = nl ? nl + 1 : p + n;
        while (*s == ' ' || *s == '\t' || *s == '\r') s++;
        n = strlen(s);
        while (n && (s[n - 1] == '\r' || s[n - 1] == ' ')) s[--n] = 0;
        if (!*s || *s == ';') continue; // пустая строка или комментарий
        int nt;
        if (*s == '.') { // директива
            nt = split_words(s, tok, 16);
            if (!strcmp(tok[0], ".class")) snprintf(clsname, sizeof clsname, "%s", tok[nt - 1]);
            else if (!strcmp(tok[0], ".super")) snprintf(super, sizeof super, "%s", tok[nt - 1]);
            else if (!strcmp(tok[0], ".source")) {}
            else if (!strcmp(tok[0], ".field")) {
                Field *fl = &cfields[ncfields++];
                fl->access = access_of(tok + 1, nt - 3);
                snprintf(fl->name, sizeof fl->name, "%s", tok[nt - 2]);
                snprintf(fl->desc, sizeof fl->desc, "%s", tok[nt - 1]);
            } else if (!strcmp(tok[0], ".method")) {
                char *paren = strchr(tok[nt - 1], '('); // последний элемент — «имя(аргументы)возврат»
                access = access_of(tok + 1, nt - 1);
                snprintf(mname, sizeof mname, "%.*s", (int)(paren - tok[nt - 1]), tok[nt - 1]);
                snprintf(mdesc, sizeof mdesc, "%s", paren);
                nbcode = nalabel = stack = locals = 0;
            } else if (!strcmp(tok[0], ".limit")) {
                if (!strcmp(tok[1], "stack")) stack = atoi(tok[2]);
                else locals = atoi(tok[2]);
            } else if (!strcmp(tok[0], ".end")) {
                Buf code = {0};
                int bad = asm_encode(&code);
                if (bad || !code.n) { /* текст ошибки переносится в другой буфер: asm_err участвует и слева, и справа */
                    char msg[512];
                    snprintf(msg, sizeof msg, "%s", bad ? asm_err : "пустой метод");
                    free(code.p);
                    ASM_ERR_OUT("%s: %s", mname, msg);
                }
                asm_method(&methods, access, mname, mdesc, stack, locals, &code);
                free(code.p);
                nm++;
            } else ASM_ERR_OUT("неизвестная директива %s", tok[0]);
            continue;
        }
        char *c = strchr(s, ':'); // метка — слово без пробелов до «:» (двоеточие внутри строкового литерала не считается)
        if (c && (!strpbrk(s, " \t\"") || strpbrk(s, " \t\"") > c)) {
            *c = 0;
            snprintf(alabel[nalabel].name, sizeof alabel[0].name, "%s", s);
            alabel[nalabel++].idx = nbcode;
            s = c + 1;
            while (*s == ' ') s++;
            if (!*s) continue;
        }
        Bc *b = &bcode[nbcode++];
        char *sp = strchr(s, ' ');
        memset(b, 0, sizeof *b);
        if (!sp) snprintf(b->mn, sizeof b->mn, "%s", s);
        else if (sp[1] == '"') { // строковый литерал целиком
            *sp = 0;
            snprintf(b->mn, sizeof b->mn, "%s", s);
            snprintf(b->x, sizeof b->x, "%s", sp + 1);
        } else {
            *sp = 0;
            snprintf(b->mn, sizeof b->mn, "%s", s);
            nt = split_words(sp + 1, tok, 2);
            snprintf(b->x, sizeof b->x, "%s", tok[0]);
            if (nt > 1) snprintf(b->y, sizeof b->y, "%s", tok[1]);
        }
    }
    if (!*clsname) ASM_ERR_OUT("нет директивы .class");
    bput(&out, "\xCA\xFE\xBA\xBE", 4);
    bint(&out, 0, 2);
    bint(&out, 49, 2); // minor 0, major 49
    cp_write(&out);
    bint(&out, 0x0031, 2); // public final — так требует ABI проекта
    bint(&out, cp_class(clsname), 2);
    bint(&out, cp_class(super), 2);
    bint(&out, 0, 2); // интерфейсов нет
    bint(&out, ncfields, 2);
    for (int k = 0; k < ncfields; k++) { // поле: флаги, имя, дескриптор, без атрибутов
        bint(&out, cfields[k].access, 2);
        bint(&out, cp_utf8(cfields[k].name), 2);
        bint(&out, cp_utf8(cfields[k].desc), 2);
        bint(&out, 0, 2);
    }
    bint(&out, nm, 2);
    if (methods.n) bput(&out, methods.p, methods.n);
    bint(&out, 0, 2); // атрибутов класса нет
    free(methods.p);
    *len = out.n;
    return out.p;
}

/* ===================== Запуск на JVM ===================== */

static long run_timeout = 30000; /* предел времени одного запуска, мс: зацикленная программа не повесит запуск */
static char jvm_exc[512];        /* текст исключения последнего запуска (пусто — программа завершилась нормально) */

/* Тексты исключений времени выполнения — те же, что в интерпретаторе HW4. */
static const char *const EXC_NAME[] = {"ArithmeticException", "ArrayIndexOutOfBoundsException",
                                       "OutOfMemoryError", "StackOverflowError", NULL};
static const char *const EXC_TEXT[] = {"деление на ноль", "выход за границы массива",
                                       "нехватка памяти", "слишком глубокая рекурсия"};

/* Текст исключения по первой строке трассы JVM:
   Exception in thread "main" java.lang.ArithmeticException: / by zero */
static const char *exc_text(const char *trace, char *buf, size_t cap) {
    char name[128] = "", msg[256] = "";
    const char *rest = strstr(trace, "in thread \"main\" "), *simple;
    int l, c;
    if (!rest) {
        snprintf(buf, cap, "ошибка запуска JVM: %.256s", trace);
        strtok(buf, "\n");
        return buf;
    }
    sscanf(rest + 17, "%127[^:\n]: %255[^\n]", name, msg);
    simple = strrchr(name, '.');
    simple = simple ? simple + 1 : name;
    for (int k = 0; EXC_NAME[k]; k++)
        if (!strcmp(simple, EXC_NAME[k])) return strcpy(buf, EXC_TEXT[k]);
    /* проверки assert/assume (бонус): вид проверки и позиция берутся из сообщения исключения */
    if (sscanf(msg, "assert %d:%d", &l, &c) == 2) {
        snprintf(buf, cap, "провал assert (%d:%d)", l, c);
        return buf;
    }
    if (sscanf(msg, "assume %d:%d", &l, &c) == 2) {
        snprintf(buf, cap, "нарушение assume (%d:%d)", l, c);
        return buf;
    }
    if (*msg) snprintf(buf, cap, "%s: %s", simple, msg);
    else snprintf(buf, cap, "%s", simple);
    return buf;
}

/* Заключает аргумент в кавычки для /bin/sh: '…'; кавычка внутри — как '\''. */
static const char *sh_quote(const char *s, char *buf, size_t cap) {
    size_t n = 1;
    buf[0] = '\'';
    for (; *s && n + 5 < cap; s++) {
        if (*s == '\'') n += snprintf(buf + n, cap - n, "'\\''");
        else buf[n++] = *s;
    }
    buf[n++] = '\'';
    buf[n] = 0;
    return buf;
}

/* Выполняет команду через /bin/sh, собирая её вывод (stdout и stderr); возвращает код выхода. */
static int run_capture(const char *cmd, char *buf, size_t cap) {
    FILE *f = popen(cmd, "r");
    size_t n = 0;
    int st;
    if (!f) return -1;
    for (int ch; (ch = fgetc(f)) != EOF;)
        if (n + 1 < cap) buf[n++] = ch;
    buf[n] = 0;
    st = pclose(f);
    return WIFEXITED(st) ? WEXITSTATUS(st) : -1;
}

/* Исполняемый файл java: ключ -java, FUNNY_JAVA, JAVA_HOME, java_home, установленные JDK
   (новые первыми), PATH. Возвращает путь в новой строке или NULL. */
static char *find_java(const char *explicit) {
    static char cand[24][1024];
    char buf[8192], *home = getenv("JAVA_HOME");
    int n = 0;
    glob_t g = {0};
#define ADD(s) do { const char *s_ = (s); if (s_ && *s_ && n < 24) snprintf(cand[n++], 1024, "%s", s_); } while (0)
    ADD(explicit);
    ADD(getenv("FUNNY_JAVA"));
    if (home) ADD(path_join(home, "bin/java"));
    if (run_capture("/usr/libexec/java_home 2>/dev/null", buf, sizeof buf) == 0) {
        strtok(buf, "\r\n");
        ADD(path_join(buf, "bin/java"));
    }
    glob("/Library/Java/JavaVirtualMachines/*/Contents/Home/bin/java", GLOB_ERR, NULL, &g);
    for (int k = (int)g.gl_pathc - 1; k >= 0; k--) ADD(g.gl_pathv[k]);
    globfree(&g);
    ADD("java");
    for (int k = 0; k < n; k++) { /* годится тот java, что отвечает на -version */
        char cmd[4200];
        snprintf(cmd, sizeof cmd, "%s -version 2>&1", sh_quote(cand[k], buf, sizeof buf));
        if (run_capture(cmd, buf, sizeof buf) == 0 && strchr(buf, '"')) return strdup(cand[k]);
    }
#undef ADD
    return NULL;
}

/* funny-runtime.jar: ключ -cp, FUNNY_RUNTIME, затем поиск от каталога исходника вверх по дереву.
   Возвращает путь в новой строке или NULL. */
static char *find_runtime(const char *explicit, const char *srcdir) {
    static const char *const rel[] = {"funny-runtime.jar", "runtime/funny-runtime.jar", "project/runtime/funny-runtime.jar"};
    char d[4096];
    if (explicit) return strdup(explicit);
    if (getenv("FUNNY_RUNTIME")) return strdup(getenv("FUNNY_RUNTIME"));
    if (!realpath(srcdir, d)) snprintf(d, sizeof d, "%s", srcdir);
    for (char *e = d + strlen(d); e; e = strrchr(d, '/')) {
        for (int k = 0; k < 3; k++) {
            struct stat st;
            char *p = path_join(d, rel[k]);
            if (!stat(p, &st) && !S_ISDIR(st.st_mode)) return p;
            free(p);
        }
        if (e == d) break;
        *e = 0;
    }
    return NULL;
}

/* Текущее время в миллисекундах. */
static long now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000L + ts.tv_nsec / 1000000;
}

/* Запускает собранный класс на JVM: stdout — в buf, текст исключения — в jvm_exc (по первой
   строке трассы на stderr). По истечении run_timeout процесс снимается. Возвращает 0 или -1,
   если программу не удалось запустить. */
static int jvm_exec(const char *java, const char *jar, const char *dir, const char *cls, char *buf, size_t cap) {
    char cp[8192], line[1024];
    int fd[2], timed = 0, st = 0;
    FILE *err = tmpfile();
    pid_t pid;
    jvm_exc[0] = buf[0] = 0;
    if (!err || pipe(fd)) {
        if (err) fclose(err);
        return -1;
    }
    snprintf(cp, sizeof cp, "%s:%s", dir, jar);
    fflush(NULL);
    pid = fork();
    if (!pid) { /* потомок: stdout → канал, stderr → временный файл */
        dup2(fd[1], 1);
        dup2(fileno(err), 2);
        close(fd[0]);
        close(fd[1]);
        execl(java, java, "-cp", cp, cls, (char *)0);
        _exit(127);
    }
    close(fd[1]);
    if (pid < 0) {
        close(fd[0]);
        fclose(err);
        return -1;
    }
    for (long deadline = now_ms() + run_timeout;;) { /* читаем stdout, пока не закроется канал или не выйдет время */
        struct pollfd p = {fd[0], POLLIN, 0};
        long left = deadline - now_ms();
        ssize_t k;
        if (left <= 0) { timed = 1; break; }
        if (poll(&p, 1, left) == 0) continue;
        k = read(fd[0], line, sizeof line);
        if (k <= 0) break;
        if (strlen(buf) + k < cap) strncat(buf, line, k);
    }
    close(fd[0]);
    if (timed) kill(pid, SIGKILL);
    if (timed) /* после сигнала не ждём бесконечно: процесс должен завершиться сам */
        for (int k = 0; k < 20 && waitpid(pid, &st, WNOHANG) == 0; k++) usleep(50000);
    else waitpid(pid, &st, 0);
    if (timed) strcpy(jvm_exc, "превышено время исполнения");
    else {
        rewind(err);
        if (fgets(line, sizeof line, err) && WIFEXITED(st) && WEXITSTATUS(st)) exc_text(line, jvm_exc, sizeof jvm_exc);
        else if (!WIFEXITED(st) || WEXITSTATUS(st)) { /* java не запустился или убит */
            fclose(err);
            return -1;
        }
    }
    fclose(err);
    strtok(buf, "\r\n"); /* результат — первая строка stdout */
    return 0;
}


/* ===================== Командная строка ===================== */

static const char *const USAGE =
    "funnyc — компилятор Funny в байт-код JVM\n\n"
    "Использование:\n"
    "  funnyc [опции] файл.funny [--run имя аргументы...]\n"
    "  funnyc test        все тесты\n\n"
    "Опции:\n"
    "  -o каталог    куда писать .j и .class (по умолчанию — рядом с исходником)\n"
    "  -O0           отключить оптимизации IR\n"
    "  -java путь    исполняемый файл java (по умолчанию: FUNNY_JAVA, JAVA_HOME, java_home, установленные JDK, PATH)\n"
    "  -cp путь      funny-runtime.jar (по умолчанию ищется от каталога исходника вверх)\n"
    "  -timeout 30s  предел времени одного запуска на JVM\n"
    "  -v            подробный вывод\n"
    "  --run         после сборки исполнить функцию с аргументами (числа или [1,2,3]) и напечатать результат\n"
    "  --no-run      не запускать main, даже если она есть\n"
    "Бонусы:\n"
    "  --runtime-asserts  проверки assert/assume во время выполнения (нарушение — исключение)\n"
    "  --pojo             кортежи возвратов — классы Result$имя вместо int[] / Object[]\n";

/* Ошибка в командной строке: сообщение, подсказка и код 2. */
static int usage_err(const char *fmt, ...) {
    va_list ap;
    fputs("funnyc: ", stderr);
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fprintf(stderr, "\n%s", USAGE);
    return 2;
}

/* Ошибка сборки или запуска: сообщение и код 1. */
static int cli_fail(const char *fmt, ...) {
    va_list ap;
    fputs("funnyc: ", stderr);
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fputc('\n', stderr);
    return 1;
}

/* Предел времени из ключа -timeout: число с единицей ms, s или m (по умолчанию s); <= 0 — ошибка. */
static long parse_timeout(const char *s) {
    char *end;
    double v = strtod(s, &end);
    if (end == s) return 0;
    if (!strcmp(end, "ms")) v /= 1000;
    else if (!strcmp(end, "m")) v *= 60;
    else if (*end && strcmp(end, "s")) return 0;
    return v > 0 && v < 1e9 ? (long)(v * 1000) : 0;
}

/* Имя класса по имени файла: должно быть допустимым именем в JVM и не подменять класс рантайма. */
static const char *class_name(const char *file, char *buf, size_t cap) {
    char b[512];
    const char *base = strrchr(file, '/');
    char *dot;
    base = base ? base + 1 : file;
    snprintf(b, sizeof b, "%s", base);
    dot = strrchr(b, '.');
    if (dot) *dot = 0;
    for (char *p = b; *p; p++)
        if (!((*p >= '0' && *p <= '9') || (*p >= 'A' && *p <= 'Z') || (*p >= 'a' && *p <= 'z') || *p == '_')) *p = '_';
    if (!*b) return strcpy(buf, "Funny");
    snprintf(buf, cap, "%s%s%s", *b >= '0' && *b <= '9' ? "F" : "", b, strcmp(b, J_RUNTIME) ? "" : "Module");
    return buf;
}

/* Вызов из --run: находит функцию, проверяет число и типы аргументов. 0 — успех, -1 — ошибка (текст в err). */
static int parse_run(const char *name, int nargs, char **args, RunCall *rc, char *err, size_t cap) {
    rc->fi = ir_find(name);
    if (rc->fi < 0) {
        snprintf(err, cap, "в модуле нет функции %s", name);
        return -1;
    }
    rc->nargs = nargs;
    if (nargs != fns[rc->fi].npar) {
        snprintf(err, cap, "у функции %s параметров: %d, передано: %d", name, fns[rc->fi].npar, nargs);
        return -1;
    }
    for (int k = 0; k < nargs; k++) {
        RunArg *a = &rc->args[k];
        char *t, *end;
        a->n = 0;
        a->arr = args[k][0] == '[';
        if (a->arr != (fns[rc->fi].va[k] != 0)) {
            snprintf(err, cap, "аргумент %d: ожидался %s", k + 1, fns[rc->fi].va[k] ? "int[]" : "int");
            return -1;
        }
        if (!args[k][0] || (a->arr && !strchr(args[k], ']'))) goto bad;
        for (t = strtok(args[k], "[,]"); t; t = strtok(NULL, "[,]")) {
            long v = strtol(t, &end, 10);
            while (*end == ' ') end++;
            if (*end || a->n == 64) goto bad;
            a->v[a->n++] = (int)v;
        }
        continue;
    bad:
        snprintf(err, cap, "аргумент %d: %s — ожидалось число или массив вида [1,2,3]", k + 1, args[k]);
        return -1;
    }
    return 0;
}

/* Создает каталог вместе с родительскими; 0 — успех. */
static int mkpath(const char *path) {
    char buf[4096];
    snprintf(buf, sizeof buf, "%s", path);
    for (char *p = buf + 1; *p; p++)
        if (*p == '/') { *p = 0; mkdir(buf, 0755); *p = '/'; }
    return mkdir(buf, 0755) && errno != EEXIST ? -1 : 0;
}

/* Собирает один класс (текст Jasmin → class-файл) и записывает его .j и .class в каталог dir.
   0 — успех, -1 — ошибка (текст в err). */
static int build_class(const char *dir, const char *name, const char *jasmin, char *err, size_t cap) {
    char base[4096], path[4200];
    size_t len;
    unsigned char *c;
    char *d = path_join(dir, name);
    snprintf(base, sizeof base, "%s", d);
    free(d);
    c = assemble(jasmin, &len);
    if (!c) {
        snprintf(err, cap, "%s: %s", name, asm_err);
        return -1;
    }
    snprintf(path, sizeof path, "%s.j", base);
    int bad = write_file(path, jasmin, strlen(jasmin));
    snprintf(path, sizeof path, "%s.class", base);
    bad |= write_file(path, c, len) != 0;
    free(c);
    if (bad) {
        snprintf(err, cap, "не удалось записать %s", base);
        return -1;
    }
    return 0;
}

/* Работа командной строки; возвращает код выхода. */
static int cli_run(int argc, char **argv) {
    const char *srcfile = NULL, *outdir = NULL, *javax = NULL, *cpx = NULL, *runname = NULL, *timeoutS = NULL;
    char **runargs = NULL;
    char err[1024], cls[512], dirbuf[4096], name[128], echo[2048], out[8192], *src, *java, *jar, *j;
    size_t len;
    int nopt = 1, verbose = 0, norun = 0, nargs = 0, have = 0;
    RunCall rc = {0};
    for (int i = 1; i < argc; i++) {
        const char *a = argv[i];
        if (!strcmp(a, "-o") || !strcmp(a, "-java") || !strcmp(a, "-cp") || !strcmp(a, "-timeout")) { /* ключ со значением */
            if (i + 1 >= argc) return usage_err("у ключа %s нет значения", a);
            i++;
            if (!strcmp(a, "-o")) outdir = argv[i];
            else if (!strcmp(a, "-java")) javax = argv[i];
            else if (!strcmp(a, "-cp")) cpx = argv[i];
            else timeoutS = argv[i];
        } else if (!strcmp(a, "--run")) {
            if (i + 1 >= argc) return usage_err("после --run нужно имя функции");
            runname = argv[++i];
            runargs = argv + i + 1;
            nargs = argc - i - 1;
            break;
        } else if (!strcmp(a, "--no-run")) norun = 1;
        else if (!strcmp(a, "--runtime-asserts")) rt_on = 1;
        else if (!strcmp(a, "--pojo")) pojo = 1;
        else if (!strcmp(a, "-O0")) nopt = 0;
        else if (!strcmp(a, "-v")) verbose = 1;
        else if (!strcmp(a, "-h") || !strcmp(a, "--help")) {
            fputs(USAGE, stdout);
            return 0;
        } else if (a[0] == '-') return usage_err("неизвестный ключ %s", a);
        else if (srcfile) return usage_err("обрабатывается один файл за запуск");
        else srcfile = a;
    }
    run_timeout = 30000;
    if (timeoutS && (run_timeout = parse_timeout(timeoutS)) <= 0)
        return usage_err("неверное значение -timeout %s — например 10s", timeoutS);
    if (!srcfile) return usage_err("не задан файл программы");
    src = read_file(srcfile, &len);
    if (!src) return cli_fail("%s: %s", srcfile, strerror(errno));
    gen_check = rt_on ? rt_gen_check : NULL; /* бонус: проверки assert/assume */
    int kind = compile_module(src, len, nopt);
    gen_check = NULL;
    if (kind) { /* диагностика front-end: каждая строка с именем файла */
        for (char *line = strtok(diag, "\n"); line; line = strtok(NULL, "\n")) fprintf(stderr, "%s: %s\n", srcfile, line);
        return 1;
    }
    if (runname) { /* echo вызова — до разбора аргументов: разбор меняет строки аргументов */
        strcpy(echo, runname);
        strcat(echo, "(");
        for (int k = 0; k < nargs; k++) strcat(echo, strcat(strcpy(name, k ? ", " : ""), runargs[k]));
        strcat(echo, ")");
        if (parse_run(runname, nargs, runargs, &rc, err, sizeof err)) return cli_fail("%s", err);
        have = 1;
    } else if (!norun) { /* без --run исполняется main без параметров, если она есть */
        strcpy(echo, "main()");
        for (int fi = 0; fi < nfn; fi++)
            if (!strcmp(fns[fi].decl->str, "main") && !fns[fi].npar) { rc.fi = fi; rc.nargs = 0; have = 1; }
    }
    class_name(srcfile, cls, sizeof cls);
    if (!outdir) outdir = dir_name(srcfile, dirbuf, sizeof dirbuf);
    if (mkpath(outdir)) return cli_fail("%s: %s", outdir, strerror(errno));
    j = gen_jasmin(cls, have ? &rc : NULL);
    int bad = build_class(outdir, cls, j, err, sizeof err);
    free(j);
    for (int fi = 0; !bad && pojo && fi < nfn; fi++) /* бонус: классы кортежей */
        if (fns[fi].nret > 1) {
            j = gen_pojo(fi);
            bad = build_class(outdir, jpojo_name(&fns[fi], name), j, err, sizeof err);
            free(j);
        }
    if (bad) return cli_fail("%s", err);
    char *base = path_join(outdir, cls);
    printf("собрано: %s.class, %s.j\n", base, base);
    free(base);
    if (!have) {
        puts("функции main без параметров нет — нечего выполнять; запуск: funnyc файл.funny --run имя аргументы");
        return 0;
    }
    java = find_java(javax);
    if (!java) return cli_fail("не найден java: укажите -java /путь/к/bin/java или JAVA_HOME");
    jar = find_runtime(cpx, dir_name(srcfile, dirbuf, sizeof dirbuf));
    if (!jar) return cli_fail("не найден funny-runtime.jar: укажите -cp путь (файл лежит в project/runtime/)");
    if (verbose) printf("запуск: %s -cp %s:%s %s\n", java, outdir, jar, cls);
    if (jvm_exec(java, jar, outdir, cls, out, sizeof out)) return cli_fail("не удалось запустить %s", java);
    if (*jvm_exc) {
        printf("%s → исключение: %s\n", echo, jvm_exc);
        return 1;
    }
    printf("%s = %s\n", echo, out);
    return 0;
}


/* ===================== Бонус 1. Проверки assert/assume во время выполнения (--runtime-asserts) ===================== */

/* Без флага assert/assume — аннотации для верификатора, кода не дают (как в HW4). С флагом предикат
   вычисляется во время выполнения, а его нарушение бросает исключение. Кванторы и формулы
   исполнять нельзя — такие проверки остаются верификатору и в рантайме пропускаются. */


/* Нарушенная проверка: функция, метка IR, на которую попадает управление, вид и позиция оператора. */
typedef struct { int fun, lab, assume, line, col; } RtFail;
static RtFail rtfail[1024];
static int nrtfail;

/* Сброс таблицы проверок перед генерацией модуля. */
static void rt_begin_module(void) { nrtfail = 0; }

/* Можно ли вычислить предикат во время выполнения: нет кванторов и вызовов формул. */
static int rt_executable(Node *e) {
    if (e->kind == N_FORALL || e->kind == N_EXISTS) return 0;
    if (e->kind == N_CALL && func_find(e->str) && func_find(e->str)->formula) return 0;
    for (Node *c = e->kid; c; c = c->next)
        if (!rt_executable(c)) return 0;
    return 1;
}

/* Точка расширения gen_check из hw04.c: оператор assert/assume → условие переходами (gen_cond из
   HW4); истина идет дальше, ложь попадает на метку нарушения, для которой кодогенератор (rt_throw)
   порождает бросок исключения. */
static void rt_gen_check(Node *s) {
    if (!rt_executable(s->kid) || nrtfail == NELEM(rtfail)) return;
    RtFail *f = &rtfail[nrtfail++];
    int ok;
    f->fun = cf;
    f->lab = newlab();
    ok = newlab();
    f->assume = s->kind == N_ASSUME;
    f->line = s->line;
    f->col = s->col;
    gen_cond(s->kid, ok, f->lab);
    gen_lab(f->lab);
    gen_lab(ok);
}

/* На метку нарушения проверки приходит бросок исключения; в сообщении — вид проверки и позиция. */
static void rt_throw(Gen *g, int lab) {
    for (int k = 0; k < nrtfail; k++) {
        RtFail *f = &rtfail[k];
        if (f->fun != (int)(g->f - fns) || f->lab != lab) continue;
        jl(g, "new java/lang/RuntimeException");
        jl(g, "dup");
        jl(g, "ldc \"%s %d:%d\"", f->assume ? "assume" : "assert", f->line, f->col);
        jl(g, "invokespecial java/lang/RuntimeException/<init>(Ljava/lang/String;)V");
        jl(g, "athrow");
        return;
    }
}


/* ===================== Тесты (funnyc test) ===================== */

static int t_total, t_failed; /* число проверок и число проваленных */
static char tdir[4096];       /* каталог для class-файлов тестов */
static char *t_java;          /* исполняемый файл java */
static char *t_jar;           /* абсолютный путь funny-runtime.jar */

/* Результат проверки: [PASS]/[FAIL] с именем; при провале — пояснение. */
static void t_check(int ok, const char *name, const char *fmt, ...) {
    va_list ap;
    t_total += ok;
    t_failed += !ok;
    if (ok) {
        printf("[PASS] %s\n", name);
        return;
    }
    printf("[FAIL] %s: ", name);
    va_start(ap, fmt);
    vprintf(fmt, ap);
    va_end(ap);
    putchar('\n');
}

/* Собирает программу (класс FunnyTest в тестовом каталоге), исполняет на JVM вызов «имя аргументы…»
   и возвращает ответ JVM в формате интерпретатора: «имя(…) = …» либо «имя(…) → исключение: …»;
   в oracle — ответ эталона, интерпретатора IR из HW4. NULL — ошибка компиляции или запуска (текст в diag). */
static const char *t_jvm_run(const char *src, const char *spec, int opts, char *oracle) {
    static char got[8192], out[8192];
    char echo[2048], name[256], err[1024], path[4200], *tok[16], *buf = strdup(spec), *j;
    unsigned char *c;
    int nt;
    size_t len;
    RunCall rc;
    gen_check = rt_on ? rt_gen_check : NULL;
    if (compile_module(src, strlen(src), opts)) {
        gen_check = NULL;
        return NULL;
    }
    gen_check = NULL;
    run_txt(spec, oracle); /* эталон исполняет только что скомпилированный модуль */
    nt = split_words(buf, tok, 16);
    strcpy(echo, tok[0]);
    strcat(echo, "(");
    for (int k = 1; k < nt; k++) {
        if (k > 1) strcat(echo, ", ");
        strcat(echo, tok[k]);
    }
    strcat(echo, ")");
    if (parse_run(tok[0], nt - 1, tok + 1, &rc, err, sizeof err)) {
        snprintf(diag, sizeof diag, "%s", err);
        return NULL;
    }
    j = gen_jasmin("FunnyTest", &rc);
    c = assemble(j, &len);
    free(j);
    if (!c) {
        snprintf(diag, sizeof diag, "%s", asm_err);
        return NULL;
    }
    snprintf(path, sizeof path, "%s/FunnyTest.class", tdir);
    write_file(path, c, len);
    free(c);
    for (int fi = 0; pojo && fi < nfn; fi++) /* бонус: классы кортежей */
        if (fns[fi].nret > 1) {
            j = gen_pojo(fi);
            if ((c = assemble(j, &len))) {
                snprintf(path, sizeof path, "%s/%s.class", tdir, jpojo_name(&fns[fi], name));
                write_file(path, c, len);
                free(c);
            }
            free(j);
        }
    free(buf);
    if (jvm_exec(t_java, t_jar, tdir, "FunnyTest", out, sizeof out)) {
        snprintf(diag, sizeof diag, "не удалось запустить %s", t_java);
        return NULL;
    }
    strcpy(got, echo);
    strcat(got, *jvm_exc ? " → исключение: " : " = ");
    strcat(got, *jvm_exc ? jvm_exc : out);
    return got;
}

/* Сверка ответа JVM с ожиданием и с эталоном; с оптимизациями и без ответ одинаковый. */
static void t_case(const char *name, const char *src, const char *spec, const char *want) {
    char oracle[8192], full[2304];
    for (int o = 1; o >= 0; o--) {
        const char *got = t_jvm_run(src, spec, o, oracle);
        snprintf(full, sizeof full, "%s [%s]", name, o ? "-O1" : "-O0");
        if (!got) t_check(0, full, "%s", diag);
        else if (strcmp(got, want)) t_check(0, full, "получено %s, ожидалось %s", got, want);
        else t_check(!strcmp(got, oracle), full, "JVM дала %s, интерпретатор %s", got, oracle);
    }
}

/* Запуск с заранее вычисленным ответом: файл примера или текст программы. */
typedef struct { const char *name, *src, *spec, *want; } TCase;

/* Запуски примеров курса: файл относительно project/examples, вызов, ответ. */
static const TCase T_EXAMPLES[] = {
    {"step01/good_basic.funny", "main", "main", "main() = 7"},
    {"step01/good_parentheses.funny", "main", "main", "main() = -3"},
    {"step01/good_precedence.funny", "main", "main", "main() = 3"},
    {"step01/good_unary.funny", "main", "main", "main() = 1"},
    {"step02/good_calls_single.funny", "main", "main", "main() = 5"},
    {"step02/good_nested_calls.funny", "main", "main", "main() = 8"},
    {"step03/good_chain_multi.funny", "main", "main", "main() = 9"},
    {"step03/good_multi_return.funny", "main", "main", "main() = 1"},
    {"step04/good_if_basic.funny", "abs -5", "abs -5", "abs(-5) = 5"},
    {"step04/good_if_basic.funny", "abs 7", "abs 7", "abs(7) = 7"},
    {"step04/good_nested_if.funny", "choose 3 2", "choose 3 2", "choose(3, 2) = 3"},
    {"step04/good_nested_if.funny", "choose -1 2", "choose -1 2", "choose(-1, 2) = 2"},
    {"step04/good_nested_if.funny", "choose 2 3", "choose 2 3", "choose(2, 3) = 3"},
    {"step04/good_nested_if.funny", "choose -5 -9", "choose -5 -9", "choose(-5, -9) = -9"},
    {"step05/good_while_basic.funny", "sum 4", "sum 4", "sum(4) = 6"},
    {"step06/good_array_head.funny", "head [4,5,6]", "head [4,5,6]", "head([4,5,6]) = 4"},
    {"step06/good_arrays_read_copy.funny", "head [7,8]", "head [7,8]", "head([7,8]) = 7"},
    {"step07/good_array_update_nested.funny", "setdiag [9,9,9]", "setdiag [9,9,9]", "setdiag([9,9,9]) = [1, 3, 9]"},
    {"step07/good_array_update_sugar.funny", "setfirst [1,2,3]", "setfirst [1,2,3]", "setfirst([1,2,3]) = [42, 2, 3]"},
    {"step07/growarray.funny", "growarray", "growarray", "growarray() = [42, 0, 0, 17]"},
    {"step08/good_length_bounds.funny", "getlast [1,2,3]", "getlast [1,2,3]", "getlast([1,2,3]) = 3"},
    {"step08/good_length_sum.funny", "sum2 [1,2,3,4]", "sum2 [1,2,3,4]", "sum2([1,2,3,4]) = 5"},
    {"step09/good_requires_ensures.funny", "incpos 5", "incpos 5", "incpos(5) = 6"},
    {"step10/good_invariant_sum.funny", "sum 5", "sum 5", "sum(5) = 10"},
    {"step11/good_assert_assume.funny", "safe_div 7 2", "safe_div 7 2", "safe_div(7, 2) = 3"},
    {"step11/good_assert_assume.funny", "safe_div 7 0", "safe_div 7 0", "safe_div(7, 0) → исключение: деление на ноль"},
    {"step12/good_formulas_sorted.funny", "check_sorted [1,2,2,4]", "check_sorted [1,2,2,4]", "check_sorted([1,2,2,4]) = 1"},
    {"step12/good_formulas_sorted.funny", "check_sorted [1,3,2]", "check_sorted [1,3,2]", "check_sorted([1,3,2]) = 0"},
    {"step13/good_recursion_fact.funny", "fact 5", "fact 5", "fact(5) = 120"},
    {"step14/good_minmax_normalize.funny", "minmax [3,1,4]", "minmax [3,1,4]", "minmax([3,1,4]) = 1, 4"},
    {"step14/good_minmax_normalize.funny", "normalize [3,1,4]", "normalize [3,1,4]", "normalize([3,1,4]) = [1, 4, 4]"},
    {"step14/good_minmax_normalize.funny", "normalize [5,5]", "normalize [5,5]", "normalize([5,5]) = [5, 5]"},
    {"step14/reverse.funny", "main [1,2,3,4] 4", "main [1,2,3,4] 4", "main([1,2,3,4], 4) = [4, 3, 2, 1]"},
    {"step14/reverse.funny", "main [1,2,3] 3", "main [1,2,3] 3", "main([1,2,3], 3) = [3, 2, 1]"},
    {"step14/reverse.funny", "main [7] 1", "main [7] 1", "main([7], 1) = [7]"},
    {"step14/sqrt.funny", "main 10", "main 10", "main(10) = 3"},
    {"step14/sqrt.funny", "main 16", "main 16", "main(16) = 4"},
    {"step14/sqrt.funny", "main 0", "main 0", "main(0) = 0"},
    {"step14/sqrt.funny", "main 15", "main 15", "main(15) = 3"},
    {"reverse.txt", "main [1,2,3,4,5] 5", "main [1,2,3,4,5] 5", "main([1,2,3,4,5], 5) = [5, 4, 3, 2, 1]"},
    {"sqrt.txt", "main 100", "main 100", "main(100) = 10"},
};

/* Крайние случаи кодогенерации и времени выполнения: программа, вызов, ответ. */
static const TCase T_EDGES[] = {
    {"большая константа", "main() returns r:int { r = 2147483647 - 1; }", "main", "main() = 2147483646"},
    {"переполнение — по модулю 2^32", "main() returns r:int { r = 2147483647 + 1; }", "main", "main() = -2147483648"},
    {"деление на ноль — исключение", "f(x:int) returns r:int { r = 10 / x; }", "f 0", "f(0) → исключение: деление на ноль"},
    {"INT_MIN / -1 — переполнение, а не ошибка", "f(x:int) returns r:int { r = x / -1; }", "f -2147483648", "f(-2147483648) = -2147483648"},
    {"деление отрицательных усекается к нулю", "f(a:int) returns r:int { r = a / 3; }", "f -7", "f(-7) = -2"},
    {"чтение за границами — исключение", "f(a:int[]) returns r:int { r = a[3]; }", "f [1,2]", "f([1,2]) → исключение: выход за границы массива"},
    {"запись по отрицательному индексу — исключение", "f(a:int[], i:int) returns b:int[] { b = a; b[i] = 1; }", "f [1,2] -1", "f([1,2], -1) → исключение: выход за границы массива"},
    {"запись за конец растягивает массив", "f(a:int[]) returns b:int[] { b = a; b[4] = 9; }", "f [1,2]", "f([1,2]) = [1, 2, 0, 0, 9]"},
    {"массив — значение: оригинал не меняется", "f(a:int[]) returns r:int { b = a; b[0] = 9; r = a[0] * 10 + b[0]; }", "f [1]", "f([1]) = 19"},
    {"пустой массив у int[]-локальной", "f() returns r:int uses t:int[] { t[1] = 5; r = length(t); }", "f", "f() = 2"},
    {"пустой массив у переменной-возврата", "f() returns b:int[] { b[2] = 7; }", "f", "f() = [0, 0, 7]"},
    {"кортеж с массивом",
     "f(a:int[]) returns x:int, y:int[] { x = a[0]; y = a; y[1] = x + 1; } g(p:int[]) returns r:int { k, m = f(p); r = k + m[1]; }",
     "g [5,0]", "g([5,0]) = 11"},
    {"кортеж из трех чисел",
     "f(a:int) returns x:int, y:int, z:int { x = a; y = a * 2; z = a * 3; } main() returns r:int { p, q, s = f(4); r = p + q + s; }",
     "main", "main() = 24"},
    {"шесть параметров", "f(a:int, b:int, c:int, d:int, e:int, g:int) returns r:int { r = a - b + c - d + e - g; }",
     "f 1 2 3 4 5 6", "f(1, 2, 3, 4, 5, 6) = -3"},
    {"девять слотов",
     "main() returns r:int { a = 1; b = 2; c = 3; d = 4; e = 5; g = 6; h = 7; k = 8; r = a + b + c + d + e + g + h + k; }",
     "main", "main() = 36"},
    {"короткое замыкание and: второй операнд не вычисляется",
     "f(a:int[], i:int) returns r:int { if (i < length(a) and a[i] > 0) r = 1; else r = 0; }", "f [3,1] 5", "f([3,1], 5) = 0"},
    {"короткое замыкание and: оба операнда",
     "f(a:int[], i:int) returns r:int { if (i < length(a) and a[i] > 0) r = 1; else r = 0; }", "f [3,1] 0", "f([3,1], 0) = 1"},
    {"not, or и импликация",
     "f(a:int, b:int) returns r:int { if (not (a < b) or a == 0) r = 1; else r = 2; if (a > 0 -> b > 0) r = r * 10; }",
     "f 5 5", "f(5, 5) = 10"},
    {"рекурсия",
     "fib(n:int) returns r:int { if (n < 2) r = n; else { a = fib(n - 1); b = fib(n - 2); r = a + b; } }",
     "fib 15", "fib(15) = 610"},
    {"бесконечная рекурсия — исключение", "f(x:int) returns r:int { r = f(x) + 1; }", "f 1", "f(1) → исключение: слишком глубокая рекурсия"},
    {"вложенные циклы",
     "main() returns r:int { i = 0; r = 0; while (i < 4) { j = 0; while (j < i) { r = r + j; j = j + 1; } i = i + 1; } }",
     "main", "main() = 4"},
    {"main с параметром", "main(x:int) returns r:int { r = x * 2; }", "main 21", "main(21) = 42"},
    {"uses-локальные обоих типов",
     "f(a:int[]) returns r:int uses i:int, t:int[] { i = 2; t = a; t[i] = i; r = t[i] + length(t); }", "f [1,1,1]", "f([1,1,1]) = 5"},
    {"тип int[] выводится по индексированной записи", "f() returns r:int { a[0] = 1; a[1] = a[0] + 1; r = length(a); }",
     "f", "f() = 2"},
    {"формула без ';' в конце", "sq(x:int) => x * x >= 0 main(n:int) returns x:int { x = 3; assert sq(x); }", "main 1", "main(1) = 3"},
    {"вложенный квантор с тем же именем",
     "f(n:int) returns r:int { assert forall (i:int | 0 <= i and i < n -> exists (i:int | i == n)); r = 1; }", "f 3", "f(3) = 1"},
};

/* Встроенные тесты HW2–HW4 и прогон файлов примеров с ожиданием по имени — как в make test HW4;
   их собственный вывод при этом не печатается. */
static void t_frontend(void) {
    static char log[1 << 16];
    char buf[4096];
    FILE *f = fmemopen(log, sizeof log, "w"), *saved = out;
    glob_t g = {0};
    int n, s1 = dup(1), null = open("/dev/null", O_WRONLY);
    out = f;
    fflush(stdout);
    dup2(null, 1);
    n = test_ast() + test_sem() + test_ir();
    glob(strcat(strcpy(buf, P_EXAMPLES), "/*/*.funny"), 0, NULL, &g);
    quiet = true;
    run_spec = NULL;
    n += test_examples(g.gl_pathc, g.gl_pathv);
    quiet = false;
    fflush(stdout);
    dup2(s1, 1);
    close(null);
    close(s1);
    out = saved;
    fclose(f);
    globfree(&g);
    t_check(n == 0, "встроенные тесты front-end (HW2–HW4) и файлы примеров", "провалено: %d", n);
}

/* Файлы с ошибками отклоняются с диагностикой «строка:столбец: …», верные — компилируются. */
static void t_negative(void) {
    glob_t g = {0};
    int bad = 0, total = 0;
    glob(strcat(strcpy((char[4096]){0}, P_EXAMPLES), "/*/*.funny"), 0, NULL, &g);
    for (int k = 0; k < (int)g.gl_pathc; k++) {
        size_t len;
        char *src = read_file(g.gl_pathv[k], &len);
        const char *base = strrchr(g.gl_pathv[k], '/') + 1;
        int expect_bad = !strncmp(base, "bad_", 4) || strstr(g.gl_pathv[k], "good_while_nested"), l, c;
        total++;
        if (!src) { bad++; continue; }
        int kind = compile_module(src, len, 1);
        int ok = expect_bad ? kind != 0 && sscanf(diag, "%d:%d:", &l, &c) == 2 : kind == 0;
        if (!ok) { bad++; printf("[FAIL] %s: %s\n", g.gl_pathv[k], kind ? diag : "ожидалась ошибка компиляции"); }
        free(src);
    }
    globfree(&g);
    t_check(!bad, "отрицательные сценарии и верные файлы примеров", "провалено: %d из %d", bad, total);
}

/* Прогон таблицы: имя — файл относительно project/examples (или файл .txt в каталоге проекта),
   в таблице крайних случаев имя — произвольное, а программа задана текстом. */
static void t_run_table(const TCase *t, int n, int from_file) {
    for (int k = 0; k < n; k++) {
        size_t len;
        char name[512], *path, *src;
        const char *dot = strrchr(t[k].name, '.');
        path = !from_file ? NULL : dot && !strcmp(dot, ".txt") ? strdup(t[k].name) : path_join(P_EXAMPLES, t[k].name);
        src = from_file ? read_file(path, &len) : strdup(t[k].src);
        snprintf(name, sizeof name, "%s --run %s", t[k].name, t[k].spec);
        if (!src) t_check(0, name, "не читается %s", path);
        else t_case(name, src, t[k].spec, t[k].want);
        free(src);
        free(path);
    }
}

/* Вызов командной строки с перехватом вывода; возвращает код выхода, весь выведенный текст — в buf.
   Аргументы копируются в записываемые буферы: разбор --run меняет строки на месте. */
static int t_cli(char *buf, size_t cap, char *const *args, int n) {
    char path[4200], *text, stash[16][512], *copy[16];
    int s1 = dup(1), s2 = dup(2), fd, code;
    size_t len;
    for (int k = 0; k < n && k < 16; k++) { snprintf(stash[k], sizeof stash[k], "%s", args[k]); copy[k] = stash[k]; }
    snprintf(path, sizeof path, "%s/console.txt", tdir);
    fflush(stdout);
    fflush(stderr);
    fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    dup2(fd, 1);
    dup2(fd, 2);
    code = cli_run(n, copy);
    fflush(stdout);
    fflush(stderr);
    dup2(s1, 1);
    dup2(s2, 2);
    close(fd);
    close(s1);
    close(s2);
    text = read_file(path, &len);
    snprintf(buf, cap, "%s", text ? text : "");
    free(text);
    return code;
}

#define T_DIR "@DIR@" /* в таблице: каталог вывода теста (с возможным хвостом пути) */
#define T_ABS P_EXAMPLES "/step04/good_if_basic.funny"

/* Случаи командной строки: аргументы, ожидаемые код выхода и текст вывода. */
static const struct { const char *name; const char *args[9]; int code; const char *want; } T_CLI[] = {
    {"нет файла", {NULL}, 2, "не задан файл"},
    {"неизвестный ключ", {"-zzz", NULL}, 2, "неизвестный ключ"},
    {"ключ без значения", {"-o", NULL}, 2, "нет значения"},
    {"--run без имени функции", {"--run", NULL}, 2, "нужно имя функции"},
    {"два файла", {T_ABS, T_ABS, NULL}, 2, "один файл за запуск"},
    {"файл не существует", {T_DIR "/no.funny", NULL}, 1, "No such file or directory"},
    {"ошибка компиляции",
     {"-o", T_DIR, P_EXAMPLES "/step01/bad_unknown_identifier.funny", NULL}, 1,
     "2:9: семантическая ошибка: неизвестное имя 'x'"},
    {"нет такой функции", {"-o", T_DIR, T_ABS, "--run", "nosuch", NULL}, 1, "нет функции nosuch"},
    {"неверное число аргументов", {"-o", T_DIR, T_ABS, "--run", "abs", NULL}, 1, "параметров: 1"},
    {"несовместимый тип аргумента", {"-o", T_DIR, T_ABS, "--run", "abs", "[1,2]", NULL}, 1, "ожидался int"},
    {"нечисловой аргумент", {"-o", T_DIR, T_ABS, "--run", "abs", "x", NULL}, 1, "ожидалось число"},
    {"неверный -timeout", {"-timeout", "abc", T_ABS, NULL}, 2, "неверное значение -timeout"},
    {"успех", {"-o", T_DIR, T_ABS, "--run", "abs", "-7", NULL}, 0, "abs(-7) = 7"},
    {"исключение времени выполнения",
     {"-o", T_DIR, P_EXAMPLES "/step11/good_assert_assume.funny", "--run", "safe_div", "1", "0", NULL}, 1,
     "safe_div(1, 0) → исключение: деление на ноль"},
    {"main без параметров", {"-o", T_DIR, P_EXAMPLES "/step01/good_basic.funny", NULL}, 0, "main() = 7"},
    {"--no-run", {"-o", T_DIR, T_ABS, "--no-run", NULL}, 0, "нечего выполнять"},
    {"-O0", {"-O0", "-o", T_DIR, T_ABS, "--run", "abs", "-7", NULL}, 0, "abs(-7) = 7"},
    {"имя класса из имени файла", {"-o", T_DIR, P_EXAMPLES "/step07/growarray.funny", NULL}, 0, "growarray.class"},
    {"--pojo: кортеж через класс Result$minmax",
     {"--pojo", "-o", T_DIR, P_EXAMPLES "/step14/good_minmax_normalize.funny", "--run", "minmax", "[3,1,4]", NULL}, 0,
     "minmax([3,1,4]) = 1, 4"},
    {"--runtime-asserts: нарушенный assert — исключение",
     {"--runtime-asserts", "-o", T_DIR, T_DIR "/assert.funny", "--run", "f", "-1", NULL}, 1,
     "f(-1) → исключение: провал assert (1:"},
};

/* Командная строка: коды выхода, сообщения и создаваемые файлы. */
static void t_cli_test(void) {
    char dir[4096], out[65536], path[4200], *argv[9];
    const char *program = "f(x:int) returns r:int { assert x > 0; r = x + 1; }\n";
    static const char *const made[] = {"good_if_basic.j", "good_if_basic.class", "growarray.class", "Result$minmax.class"};
    snprintf(dir, sizeof dir, "%s/cli", tdir);
    mkpath(dir);
    write_file(strcat(strcpy(path, dir), "/assert.funny"), program, strlen(program));
    for (int k = 0; k < NELEM(T_CLI); k++) {
        int m = 0, ok;
        argv[m++] = "funnyc"; /* cli_run пропускает argv[0] — имя программы */
        for (; T_CLI[k].args[m - 1]; m++) /* @DIR@ заменяется каталогом теста */
            argv[m] = !strncmp(T_CLI[k].args[m - 1], "@DIR@", 5) ? path_join(dir, T_CLI[k].args[m - 1] + 5) : (char *)T_CLI[k].args[m - 1];
        int code = t_cli(out, sizeof out, argv, m);
        pojo = rt_on = 0; /* ключи бонусов не должны влиять на следующие тесты */
        ok = code == T_CLI[k].code && strstr(out, T_CLI[k].want);
        t_check(ok, T_CLI[k].name, "код %d, вывод:\n%s\nожидалось: код %d и текст %s", code, out, T_CLI[k].code, T_CLI[k].want);
        for (int q = 1; q < m; q++) /* argv[0] — литерал, не освобождается; сравнение со сдвигом на имя программы */
            if (argv[q] != T_CLI[k].args[q - 1]) free(argv[q]);
    }
    for (int k = 0; k < (int)NELEM(made); k++) { /* созданные файлы */
        snprintf(path, sizeof path, "%s/%s", dir, made[k]);
        t_check(!access(path, F_OK), made[k], "файл не создан");
    }
    unsigned char magic[4];
    snprintf(path, sizeof path, "%s/growarray.class", dir);
    FILE *f = fopen(path, "rb");
    int ok = f && fread(magic, 1, 4, f) == 4 && !memcmp(magic, "\xCA\xFE\xBA\xBE", 4);
    if (f) fclose(f);
    t_check(ok, "growarray.class — class-файл JVM", "нет магического числа class-файла");
}

/* Запускает javap -v для класса в каталоге dir и проверяет, что его вывод содержит все строки want. */
static void t_javap(const char *name, const char *dir, const char *cls, const char *const *want, int flags) {
    static char out[65536];
    char path[4200], cmd[8400], d[4096], q[3][8192];
    int ok;
    snprintf(path, sizeof path, "%s/javap", dir_name(t_java, d, sizeof d));
    if (access(path, X_OK)) {
        printf("[SKIP] %s: нет javap (%s)\n", name, path);
        return;
    }
    snprintf(cmd, sizeof cmd, "%s %s -cp %s %s 2>&1", sh_quote(path, q[0], sizeof q[0]), flags ? "-p" : "-v",
             sh_quote(dir, q[1], sizeof q[1]), sh_quote(cls, q[2], sizeof q[2]));
    ok = run_capture(cmd, out, sizeof out) == 0;
    for (int k = 0; ok && want[k]; k++) ok = strstr(out, want[k]) != NULL;
    t_check(ok, name, "javap:\n%s", ok ? "" : out);
}

/* Собирает пример minmax и проверяет class-файл средствами JDK: класс public final,
   у каждой функции метод public static с тем же именем. */
static void t_classfile(void) {
    static const char *const want[] = {"ACC_PUBLIC, ACC_FINAL", "public static int[] minmax(",
                                       "public static ImmutableIntArray normalize(", "public static void main(java.lang.String[])", NULL};
    size_t len;
    char dir[4096], path[4200], *src = read_file(P_EXAMPLES "/step14/good_minmax_normalize.funny", &len), *j;
    unsigned char *c;
    snprintf(dir, sizeof dir, "%s/javap", tdir);
    mkpath(dir);
    j = src && !compile_module(src, len, 1) ? gen_jasmin("Check", NULL) : NULL;
    c = j ? assemble(j, &len) : NULL;
    int ok = c && !write_file(strcat(strcpy(path, dir), "/Check.class"), c, len);
    free(src);
    free(j);
    free(c);
    t_check(ok, "class-файл модуля записан", "ошибка сборки: %s", asm_err);
    if (ok) t_javap("javap -v: public final класс и методы public static", dir, "Check", want, 0);
}

/* Повторная сборка того же модуля дает те же байты class-файла. */
static void t_deterministic(void) {
    size_t len = 0, n2 = 0;
    char *src = read_file(P_EXAMPLES "/step14/good_minmax_normalize.funny", &len), *j, *j2;
    unsigned char *a = NULL, *b = NULL;
    int ok = src && !compile_module(src, len, 1);
    if (ok && (j = gen_jasmin("Det", NULL))) { a = assemble(j, &len); free(j); }
    ok = ok && a && !compile_module(src, strlen(src), 1);
    if (ok && (j2 = gen_jasmin("Det", NULL))) { b = assemble(j2, &n2); free(j2); }
    ok = ok && a && b && len == n2 && !memcmp(a, b, len);
    free(src);
    free(a);
    free(b);
    t_check(ok, "детерминизм сборки class-файла", "повторные сборки различаются");
}

/* Наивное рекурсивное fib(50) исполняется десятки секунд (JIT не может ни развернуть рекурсию,
   ни предвычислить её): класс проходит верификацию, а запуск снимается по -timeout. Вычисление
   конечно: если сигнал не доставлен, процесс завершается сам. */
static void t_timeout(void) {
    static const char *program =
        "fib(n:int) returns r:int { if (n < 2) { r = n; } else { r = fib(n - 1) + fib(n - 2); } }\n";
    char out[65536], path[4200];
    char *argv[] = {"funnyc", "-O0", "-timeout", "300ms", "-cp", t_jar, "-o", tdir, path, "--run", "fib", "50", NULL};
    snprintf(path, sizeof path, "%s/hang.funny", tdir);
    write_file(path, program, strlen(program));
    int code = t_cli(out, sizeof out, argv, 12);
    int ok = code == 1 && strstr(out, "собрано:") && strstr(out, "превышено время исполнения");
    t_check(ok, "зацикленная программа снимается по -timeout", "код %d, вывод:\n%s", code, out);
}

/* Ответ JVM сверяется только с ожиданием-подстрокой: для проверок, которые эталон не моделирует. */
static void t_jvm_only(const char *name, const char *src, const char *spec, const char *want) {
    char oracle[8192];
    const char *got = t_jvm_run(src, spec, 1, oracle);
    t_check(got && strstr(got, want), name, "получено %s, ожидалось %s", got ? got : diag, want);
}

/* Бонус: POJO-кортежи — те же ответы, что у эталона; у класса кортежа есть поля и конструктор. */
static void t_pojo(void) {
    static const char *const mixed =
        "f(a:int[]) returns x:int, y:int[] { x = a[0]; y = a; y[1] = x + 1; } g(p:int[]) returns r:int { k, m = f(p); r = k + m[1]; }";
    static const char *const want[] = {"public int v0;", "public ImmutableIntArray v1;", "Result$f(int, ImmutableIntArray)", NULL};
    char dir[4096], file[4200], cls[128], *j;
    unsigned char *c = NULL;
    size_t len = 0;
    pojo = 1;
    t_case("POJO: кортеж из двух чисел",
           "f(a:int) returns x:int, y:int { x = a + 1; y = a - 1; } main() returns r:int { p, q = f(5); r = p * q; }",
           "main", "main() = 24");
    t_case("POJO: кортеж из трех чисел",
           "f(a:int) returns x:int, y:int, z:int { x = a; y = a * 2; z = a * 3; } main() returns r:int { p, q, s = f(4); r = p + q + s; }",
           "main", "main() = 24");
    t_case("POJO: кортеж с массивом", mixed, "g [5,0]", "g([5,0]) = 11");
    t_case("POJO: кортеж из двух массивов",
           "f(a:int[]) returns x:int[], y:int[] { x = a; x[0] = 1; y = a; y[1] = 2; } g(p:int[]) returns r:int { u, v = f(p); r = u[0] * 10 + v[1]; }",
           "g [0,0]", "g([0,0]) = 12");
    pojo = 0;
    snprintf(dir, sizeof dir, "%s/pojo", tdir);
    mkpath(dir);
    j = !compile_module(mixed, strlen(mixed), 1) ? gen_pojo(ir_find("f")) : NULL;
    if (j) {
        c = assemble(j, &len);
        free(j);
    }
    snprintf(file, sizeof file, "%s/%s.class", dir, jpojo_name(&fns[0], cls));
    int ok = c && !write_file(file, c, len);
    free(c);
    t_check(ok, "POJO: класс кортежа Result$f записан", "ошибка сборки: %s", asm_err);
    if (ok) t_javap("POJO: javap — поля v0, v1 и конструктор класса Result$f", dir, cls, want, 1);
}

/* Бонус: проверки assert/assume по флагу --runtime-asserts. */
static void t_asserts(void) {
    static const char *const a = "f(x:int) returns r:int { assert x > 0; r = x + 1; }";
    static const char *const s = "f(x:int) returns r:int { assume x != 0; r = 10 / x; }";
    static const char *const q = "f(n:int) returns r:int { assert forall (i:int | 0 <= i and i < n -> i >= 0); r = n; }";
    static const char *const loop =
        "f(n:int) returns r:int { i = 0; r = 1; while (i < n) { assert r > 0; r = r * 2; i = i + 1; } }";
    t_case("без флага: нарушенный assert не влияет на выполнение", a, "f -1", "f(-1) = 0");
    t_case("без флага: нарушенный assume не влияет на выполнение", s, "f 0", "f(0) → исключение: деление на ноль");
    t_case("без флага: assert с квантором", q, "f -5", "f(-5) = -5");
    rt_on = 1;
    t_case("с флагом: выполненный assert", a, "f 5", "f(5) = 6");
    t_case("с флагом: assert в цикле выполнен", loop, "f 10", "f(10) = 1024");
    t_case("с флагом: assert с квантором не проверяется", q, "f -5", "f(-5) = -5");
    /* нарушения: эталон проверки не моделирует, поэтому ответ JVM сверяется только с ожиданием */
    t_jvm_only("с флагом: нарушенный assert — исключение", a, "f -1", "f(-1) → исключение: провал assert (1:26)");
    t_jvm_only("с флагом: нарушенный assume — исключение", s, "f 0", "f(0) → исключение: нарушение assume (1:26)");
    t_jvm_only("с флагом: assert в цикле нарушен", loop, "f 40", "→ исключение: провал assert (1:");
    rt_on = 0;
}

/* Все тесты; возвращает число проваленных проверок. */
static int cmd_test(void) {
    char buf[4096];
    snprintf(tdir, sizeof tdir, "%s/funnycXXXXXX", getenv("TMPDIR") ? getenv("TMPDIR") : "/tmp");
    if (!mkdtemp(tdir)) {
        fprintf(stderr, "funnyc: не создан временный каталог %s: %s\n", tdir, strerror(errno));
        return 1;
    }
    t_java = find_java(NULL);
    if (!t_java) {
        fprintf(stderr, "funnyc: тестам нужна JVM: укажите FUNNY_JAVA или JAVA_HOME\n");
        return 1;
    }
    t_jar = realpath(P_RUNTIME, buf) ? strdup(buf) : strdup(P_RUNTIME);
    setenv("FUNNY_RUNTIME", t_jar, 1); /* CLI-тесты пишут исходники во временный каталог: авто-поиск jar оттуда не находит */
    pojo = rt_on = 0;
    t_frontend();
    t_negative();
    t_run_table(T_EXAMPLES, NELEM(T_EXAMPLES), 1);
    t_run_table(T_EDGES, NELEM(T_EDGES), 0);
    t_cli_test();
    t_classfile();
    t_deterministic();
    t_timeout();
    t_pojo();
    t_asserts();
    printf("Пройдено проверок: %d, провалено: %d\n", t_total - t_failed, t_failed);
    return t_failed;
}

/* Прогон: funnyc test — все тесты; иначе — командная строка компилятора. */
int main(int argc, char **argv) {
    out = stdout;
    if (argc == 2 && !strcmp(argv[1], "test")) return cmd_test() ? 1 : 0;
    return cli_run(argc, argv);
}
