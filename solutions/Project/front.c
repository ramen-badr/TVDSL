#include "../HW04/hw04.c"
#include "front.h"

static char diag[1 << 16];  /* диагностика последней компиляции */
static FFun flat[64];       /* функции модуля в виде для Go */
static FIns fins[1 << 16];  /* их инструкции */

/* Компиляция модуля: front-end, генерация IR и оптимизации; затем инструкции копируются подряд, а списки вызова и return — внутрь структуры. */
int funny_compile(const char *src, size_t len, int opts) {
    FILE *f = fmemopen(diag, sizeof diag, "w"), *saved = out;
    Node *m;
    int kind, k = 0;
    out = f;
    opt_const = opt_cse = opt_dce = opt_unreach = opts != 0;
    m = front(src, len, &kind);
    out = saved;
    fclose(f);
    if (kind) return kind;
    nins = nopool = nfn = nkonst = 0;
    vsp = 0;
    memset(nops, 0, sizeof nops);
    gen_module(m);
    for (int fi = 0; fi < nfn; fi++) {
        IFn *f = &fns[fi];
        int n = 0;
        if (opts) { cf = fi; optimize(); }
        flat[fi] = (FFun){.name = f->decl->str, .npar = f->npar, .nret = f->nret, .nvar = f->nv,
                          .vname = f->vn, .isarr = (const unsigned char *)f->va, .ins = fins + k};
        for (int i = f->ib; i < f->ie; i++) {
            Ins *p = &ins[i];
            FIns *q = &fins[k];
            if (p->kind == I_NONE) continue;
            *q = (FIns){.kind = (FKind)p->kind, .lab = p->lab, .dst = has_dst(i) ? p->dst : -1,
                        .a = p->a, .b = p->b, .c = p->c, .op = p->op, .fn = p->fn};
            if (p->kind == I_CALL || p->kind == I_RET) {
                q->nres = p->kind == I_CALL ? p->n : 0;
                q->nargs = p->kind == I_CALL ? p->b : p->n;
                for (int j = 0; j < q->nres; j++) q->res[j] = p->list[j];
                for (int j = 0; j < q->nargs; j++) q->args[j] = p->list[q->nres + j];
            }
            k++;
            n++;
        }
        flat[fi].nins = n;
    }
    return 0;
}

const char *funny_diag(void) { return diag; }

int funny_konst(int operand) { return kons[-1 - operand]; }

int funny_nfun(void) { return nfn; }

const FFun *funny_fun(int f) { return &flat[f]; }

void funny_run(const char *spec, char *buf) {
    out = stdout;
    run_txt(spec, buf);
}

int funny_selftest(void) {
    FILE *f = fmemopen(diag, sizeof diag, "w"), *saved = out;
    int failed;
    out = f;
    failed = test_ast() + test_sem() + test_ir();
    out = saved;
    fclose(f);
    return failed;
}

int funny_test_files(int n, char **paths, int silent) {
    FILE *f = fmemopen(diag, sizeof diag, "w"), *saved = out;
    bool q = quiet;
    int failed;
    out = f;
    quiet = silent != 0;
    run_spec = NULL;
    failed = test_examples(n, paths);
    quiet = q;
    out = saved;
    fclose(f);
    return failed;
}
