/* HW5. Ошибочная модель: Петерсон со сломанным turn (Promela / Spin).
   Классический баг, ломающий взаимное исключение: вместо "turn = OTHER"
   оба процесса записывают turn = i (очередь каждый оставляет за собой).
   Тогда условие ожидания (flag[OTHER]==0 || turn==i) выполнено сразу у обоих,
   и оба процесса могут одновременно войти в критическую секцию. */

#define OTHER (1 - i)

byte  turn;
bit   flag[2];
bit   crit0 = 0;
bit   crit1 = 0;

active [2] proctype P() {
    byte i = _pid;
    do
    :: flag[i]  = 1;
       turn     = i;                 /* БАГ: должен быть turn = OTHER */
       do
       :: (flag[OTHER] == 0) || (turn == i) -> break;
       od;
       if :: i == 0 -> crit0 = 1; :: else -> crit1 = 1; fi;
       if :: i == 0 -> crit0 = 0; :: else -> crit1 = 0; fi;
       flag[i]  = 0;
    od
}

/* Те же свойства, что и в корректной модели. Ожидание: нарушается mutex. */

ltl mutex            { [] !(crit0 && crit1) }
ltl crit0_requires_flag0 { [] (crit0 -> flag[0]) }
ltl crit1_requires_flag1 { [] (crit1 -> flag[1]) }
ltl no_starve0       { [] (flag[0] -> <> crit0) }
ltl no_starve1       { [] (flag[1] -> <> crit1) }
