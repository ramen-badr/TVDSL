/* API front-end для кодогенератора на Go. */
#ifndef FRONT_H
#define FRONT_H
#include <stddef.h>

/* Результат funny_compile. */
enum { F_OK, F_SYNTAX, F_SEMANTIC };

/* Виды инструкций IR — в том же порядке, что и в hw04.c. */
typedef enum { F_NONE, F_LABEL, F_COPY, F_BIN, F_UN, F_LOAD, F_UPDATE, F_IF, F_GOTO, F_CALL, F_RET } FKind;

/* Инструкция IR для кодогенерации; операнд — номер переменной (>= 0) или константа (< 0, значение — funny_konst). */
typedef struct {
    FKind kind;
    int lab;                /* номер метки: F_LABEL, F_IF, F_GOTO */
    int dst;                /* результат: переменная или -1 */
    int a, b, c;            /* операнды: копия и унарная — a; бинарная — a, b; load — a[b]; update — a, b, c */
    const char *op, *fn;    /* операция (+ - * / < <= > >= == !=, унарные - и length), имя вызываемой функции */
    int nres, nargs;        /* F_CALL: числа результатов и аргументов; F_RET: nargs — число возвращаемых значений */
    int res[8], args[16];   /* F_CALL: результаты и аргументы; F_RET: возвращаемые переменные */
} FIns;

/* Функция модуля. Номера переменных: параметры 0..npar-1, возвраты npar..npar+nret-1, затем локальные. */
typedef struct {
    const char *name;
    int npar, nret, nvar;       /* числа параметров, возвратов и всех переменных (= число слотов JVM) */
    const char **vname;         /* имена переменных по номерам */
    const unsigned char *isarr; /* isarr[v] != 0 — переменная v имеет тип int[] */
    int nins;                   /* число инструкций */
    FIns *ins;                  /* инструкции; удалённые оптимизатором пропущены */
} FFun;

/* Компилирует модуль: разбор, проверка типов, IR, оптимизации (opts = 0 — без них). Возвращает F_OK либо код ошибки; текст диагностики — funny_diag(). */
int funny_compile(const char *src, size_t len, int opts);
const char *funny_diag(void);
int funny_konst(int operand);
int funny_nfun(void);
const FFun *funny_fun(int f);
/* Интерпретатор IR (эталон исполнения для тестов): «имя аргументы…» → в buf «имя(…) = …» либо «имя(…) → исключение: …»; буфер — не меньше 8 КБ. */
void funny_run(const char *spec, char *buf);
/* Встроенные тесты и прогон файлов примеров (ожидание по имени файла); возвращают число проваленных. */
int funny_selftest(void);
int funny_test_files(int n, char **paths, int silent);

#endif
