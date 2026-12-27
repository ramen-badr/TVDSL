#!/bin/sh
# Бонусная автоматизация (+1 балл): прогон примеров HW6 через компилятор
# funnyc из solutions/Project. Это проверка P/Q на конкретных входах —
# она НЕ заменяет доказательства в README.md, а только их иллюстрирует.
set -e
cd "$(dirname "$0")"

# Шаг 1. Собираем компилятор проекта (если ещё не собран).
make -C ../Project funnyc >/dev/null
FUNNY=../Project/funnyc

# Шаг 2. Временный каталог для .j/.class, удаляется при выходе.
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT

# Шаг 3. Позитивный прогон: funnyc без --run сам исполняет main без параметров.
# Каждый assert компилируется в проверку на JVM (--runtime-asserts):
# нарушенный assert дал бы исключение и код возврата 1.
"$FUNNY" --runtime-asserts -o "$T" check.funny >/dev/null
echo "OK   check.funny — 12 вызовов, все постусловия выполнены"

# Шаг 4. Негативный прогон: заведомо ложный assert должен упасть с флагом...
if "$FUNNY" --runtime-asserts -o "$T" bad_check.funny >/dev/null 2>&1; then
    echo "FAIL bad_check.funny: нарушенный assert не пойман" >&2
    exit 1
fi
echo "OK   bad_check.funny с --runtime-asserts — исключение, как и ожидалось"

# ...и пройти молча без флага (проверки вставляются только им).
"$FUNNY" -o "$T" bad_check.funny >/dev/null
echo "OK   bad_check.funny без --runtime-asserts — проходит молча"

echo "Все проверки HW6 пройдены"
