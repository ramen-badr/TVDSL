package main

import (
	"bytes"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"testing"
)

// Примеры курса и рантайм — относительно каталога проекта.
var (
	examplesDir = filepath.Join("..", "..", "project", "examples")
	runtimeJar  = filepath.Join("..", "..", "project", "runtime", "funny-runtime.jar")
)

var (
	javaOnce sync.Once
	javaPath string
	javaErr  error
)

// mustJava — исполняемый файл java для тестов (FUNNY_JAVA, JAVA_HOME, java_home, установленные JDK).
func mustJava(t testing.TB) string {
	t.Helper()
	javaOnce.Do(func() { javaPath, javaErr = findJava("") })
	if javaErr != nil {
		t.Fatal("тестам нужна JVM: " + javaErr.Error())
	}
	return javaPath
}

// jvmRun — собирает программу (класс FunnyTest в отдельном каталоге) и исполняет на JVM вызов.
func jvmRun(t testing.TB, src, spec string, optimize bool) (got, oracle string) {
	t.Helper()
	funs, err := compile(src, optimize)
	if err != nil {
		t.Fatalf("компиляция:\n%s", err)
	}
	f := strings.Fields(spec)
	rc, err := parseRun(funs, f[0], f[1:])
	if err != nil {
		t.Fatal(err)
	}
	oracle = interpret(spec)
	const cls = "FunnyTest"
	dir := t.TempDir()
	class, err := assemble(genJasmin(cls, funs, rc))
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, cls+".class"), class, 0o644); err != nil {
		t.Fatal(err)
	}
	out, exc, err := execute(mustJava(t), runtimeJar, dir, cls)
	if err != nil {
		t.Fatal(err)
	}
	echo := f[0] + "(" + strings.Join(f[1:], ", ") + ")"
	if exc != "" {
		return echo + " → исключение: " + exc, oracle
	}
	return echo + " = " + out, oracle
}

// check — сверка ответа JVM с ожиданием и с эталоном; с оптимизациями и без ответ одинаковый.
func check(t *testing.T, name, src, spec, want string) {
	t.Helper()
	for _, optimize := range []bool{true, false} {
		mode := "-O0"
		if optimize {
			mode = "-O1"
		}
		got, oracle := jvmRun(t, src, spec, optimize)
		if got != want {
			t.Errorf("%s [%s]: получено %q, ожидалось %q", name, mode, got, want)
		}
		if got != oracle {
			t.Errorf("%s [%s]: JVM дала %q, интерпретатор %q", name, mode, got, oracle)
		}
	}
}

// TestFrontendSelftest — встроенные тесты, перенесённые в проект вместе с front-end.
func TestFrontendSelftest(t *testing.T) {
	if n := selftest(); n != 0 {
		t.Fatalf("провалено встроенных тестов front-end: %d", n)
	}
}

// TestExampleFiles — файлы примеров с ожиданием по имени, как в make test.
func TestExampleFiles(t *testing.T) {
	if n := testFiles(allExamples(t), true); n != 0 {
		t.Fatalf("провалено файлов: %d", n)
	}
}

// allExamples — все файлы project/examples/*/*.funny.
func allExamples(t testing.TB) []string {
	t.Helper()
	files, err := filepath.Glob(filepath.Join(examplesDir, "*", "*.funny"))
	if err != nil || len(files) == 0 {
		t.Fatalf("примеры не найдены: %v", err)
	}
	return files
}

// exampleCases — запуски примеров курса с заранее вычисленными ответами.
var exampleCases = []struct{ file, spec, want string }{
	{"step01/good_basic.funny", "main", "main() = 7"},
	{"step01/good_parentheses.funny", "main", "main() = -3"},
	{"step01/good_precedence.funny", "main", "main() = 3"},
	{"step01/good_unary.funny", "main", "main() = 1"},
	{"step02/good_calls_single.funny", "main", "main() = 5"},
	{"step02/good_nested_calls.funny", "main", "main() = 8"},
	{"step03/good_chain_multi.funny", "main", "main() = 9"},
	{"step03/good_multi_return.funny", "main", "main() = 1"},
	{"step04/good_if_basic.funny", "abs -5", "abs(-5) = 5"},
	{"step04/good_if_basic.funny", "abs 7", "abs(7) = 7"},
	{"step04/good_nested_if.funny", "choose 3 2", "choose(3, 2) = 3"},
	{"step04/good_nested_if.funny", "choose -1 2", "choose(-1, 2) = 2"},
	{"step04/good_nested_if.funny", "choose 2 3", "choose(2, 3) = 3"},
	{"step04/good_nested_if.funny", "choose -5 -9", "choose(-5, -9) = -9"},
	{"step05/good_while_basic.funny", "sum 4", "sum(4) = 6"},
	{"step06/good_array_head.funny", "head [4,5,6]", "head([4,5,6]) = 4"},
	{"step06/good_arrays_read_copy.funny", "head [7,8]", "head([7,8]) = 7"},
	{"step07/good_array_update_nested.funny", "setdiag [9,9,9]", "setdiag([9,9,9]) = [1, 3, 9]"},
	{"step07/good_array_update_sugar.funny", "setfirst [1,2,3]", "setfirst([1,2,3]) = [42, 2, 3]"},
	{"step07/growarray.funny", "growarray", "growarray() = [42, 0, 0, 17]"},
	{"step08/good_length_bounds.funny", "getlast [1,2,3]", "getlast([1,2,3]) = 3"},
	{"step08/good_length_sum.funny", "sum2 [1,2,3,4]", "sum2([1,2,3,4]) = 5"},
	{"step09/good_requires_ensures.funny", "incpos 5", "incpos(5) = 6"},
	{"step10/good_invariant_sum.funny", "sum 5", "sum(5) = 10"},
	{"step11/good_assert_assume.funny", "safe_div 7 2", "safe_div(7, 2) = 3"},
	{"step11/good_assert_assume.funny", "safe_div 7 0", "safe_div(7, 0) → исключение: деление на ноль"},
	{"step12/good_formulas_sorted.funny", "check_sorted [1,2,2,4]", "check_sorted([1,2,2,4]) = 1"},
	{"step12/good_formulas_sorted.funny", "check_sorted [1,3,2]", "check_sorted([1,3,2]) = 0"},
	{"step13/good_recursion_fact.funny", "fact 5", "fact(5) = 120"},
	{"step14/good_minmax_normalize.funny", "minmax [3,1,4]", "minmax([3,1,4]) = 1, 4"},
	{"step14/good_minmax_normalize.funny", "normalize [3,1,4]", "normalize([3,1,4]) = [1, 4, 4]"},
	{"step14/good_minmax_normalize.funny", "normalize [5,5]", "normalize([5,5]) = [5, 5]"},
	{"step14/reverse.funny", "main [1,2,3,4] 4", "main([1,2,3,4], 4) = [4, 3, 2, 1]"},
	{"step14/reverse.funny", "main [1,2,3] 3", "main([1,2,3], 3) = [3, 2, 1]"},
	{"step14/reverse.funny", "main [7] 1", "main([7], 1) = [7]"},
	{"step14/sqrt.funny", "main 10", "main(10) = 3"},
	{"step14/sqrt.funny", "main 16", "main(16) = 4"},
	{"step14/sqrt.funny", "main 0", "main(0) = 0"},
	{"step14/sqrt.funny", "main 15", "main(15) = 3"},
}

// TestExamples — примеры курса → байт-код → JVM: ответ совпадает с вычисленным заранее и с интерпретатором.
func TestExamples(t *testing.T) {
	for _, c := range exampleCases {
		src, err := os.ReadFile(filepath.Join(examplesDir, c.file))
		if err != nil {
			t.Fatal(err)
		}
		check(t, c.file+" --run "+c.spec, string(src), c.spec, c.want)
	}
}

// edgeCases — крайние случаи кодогенерации и времени выполнения.
var edgeCases = []struct{ name, src, spec, want string }{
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
	{"девять слотов", "main() returns r:int { a = 1; b = 2; c = 3; d = 4; e = 5; g = 6; h = 7; k = 8; r = a + b + c + d + e + g + h + k; }",
		"main", "main() = 36"},
	{"короткое замыкание and: второй операнд не вычисляется",
		"f(a:int[], i:int) returns r:int { if (i < length(a) and a[i] > 0) r = 1; else r = 0; }", "f [3,1] 5", "f([3,1], 5) = 0"},
	{"короткое замыкание and: оба операнда",
		"f(a:int[], i:int) returns r:int { if (i < length(a) and a[i] > 0) r = 1; else r = 0; }", "f [3,1] 0", "f([3,1], 0) = 1"},
	{"not, or и импликация",
		"f(a:int, b:int) returns r:int { if (not (a < b) or a == 0) r = 1; else r = 2; if (a > 0 -> b > 0) r = r * 10; }",
		"f 5 5", "f(5, 5) = 10"},
	{"рекурсия", "fib(n:int) returns r:int { if (n < 2) r = n; else { a = fib(n - 1); b = fib(n - 2); r = a + b; } }",
		"fib 15", "fib(15) = 610"},
	{"бесконечная рекурсия — исключение", "f(x:int) returns r:int { r = f(x) + 1; }", "f 1", "f(1) → исключение: слишком глубокая рекурсия"},
	{"вложенные циклы",
		"main() returns r:int { i = 0; r = 0; while (i < 4) { j = 0; while (j < i) { r = r + j; j = j + 1; } i = i + 1; } }",
		"main", "main() = 4"},
	{"main с параметром", "main(x:int) returns r:int { r = x * 2; }", "main 21", "main(21) = 42"},
	{"uses-локальные обоих типов", "f(a:int[]) returns r:int uses i:int, t:int[] { i = 2; t = a; t[i] = i; r = t[i] + length(t); }",
		"f [1,1,1]", "f([1,1,1]) = 5"},
	{"тип int[] выводится по индексированной записи", "f() returns r:int { a[0] = 1; a[1] = a[0] + 1; r = length(a); }",
		"f", "f() = 2"},
	{"формула без ';' в конце", "sq(x:int) => x * x >= 0 main(n:int) returns x:int { x = 3; assert sq(x); }", "main 1", "main(1) = 3"},
	{"вложенный квантор с тем же именем",
		"f(n:int) returns r:int { assert forall (i:int | 0 <= i and i < n -> exists (i:int | i == n)); r = 1; }", "f 3", "f(3) = 1"},
}

// TestEdgeCases — крайние случаи: ответы JVM сверяются с ожиданием и с интерпретатором.
func TestEdgeCases(t *testing.T) {
	for _, c := range edgeCases {
		check(t, c.name, c.src, c.spec, c.want)
	}
}

// TestNegative — файлы с ошибками отклоняются с диагностикой «строка:столбец: …», верные — компилируются.
func TestNegative(t *testing.T) {
	position := regexp.MustCompile(`(?m)^\d+:\d+: `)
	for _, f := range allExamples(t) {
		data, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		_, cerr := compile(string(data), true)
		bad := strings.HasPrefix(filepath.Base(f), "bad_") || strings.Contains(f, "good_while_nested")
		switch {
		case bad && cerr == nil:
			t.Errorf("%s: ожидалась ошибка компиляции", f)
		case bad && !position.MatchString(cerr.Error()):
			t.Errorf("%s: диагностика без позиции: %v", f, cerr)
		case !bad && cerr != nil:
			t.Errorf("%s: %v", f, cerr)
		}
	}
}

// cli — вызов командной строки с перехватом вывода; возвращает код выхода и весь выведенный текст.
func cli(t *testing.T, args ...string) (code int, output string) {
	t.Helper()
	log, err := os.CreateTemp(t.TempDir(), "console")
	if err != nil {
		t.Fatal(err)
	}
	stdout, stderr := os.Stdout, os.Stderr
	os.Stdout, os.Stderr = log, log
	code = run(args)
	os.Stdout, os.Stderr = stdout, stderr
	if _, err = log.Seek(0, io.SeekStart); err != nil {
		t.Fatal(err)
	}
	buf, err := io.ReadAll(log)
	if closeErr := log.Close(); err == nil {
		err = closeErr
	}
	if err != nil {
		t.Fatal(err)
	}
	return code, string(buf)
}

// TestCLI — командная строка: коды выхода, сообщения и создаваемые файлы.
func TestCLI(t *testing.T) {
	mustJava(t)
	dir := t.TempDir()
	abs := filepath.Join(examplesDir, "step04/good_if_basic.funny")
	cases := []struct {
		name string
		args []string
		code int
		want string // текст, который должен быть в выводе
	}{
		{"нет файла", nil, 2, "не задан файл"},
		{"неизвестный ключ", []string{"-zzz"}, 2, "неизвестный ключ"},
		{"ключ без значения", []string{"-o"}, 2, "нет значения"},
		{"--run без имени функции", []string{"--run"}, 2, "нужно имя функции"},
		{"два файла", []string{abs, abs}, 2, "один файл за запуск"},
		{"файл не существует", []string{filepath.Join(dir, "no.funny")}, 1, "no such file"},
		{"ошибка компиляции", []string{"-o", dir, filepath.Join(examplesDir, "step01/bad_unknown_identifier.funny")}, 1,
			"2:9: семантическая ошибка: неизвестное имя 'x'"},
		{"нет такой функции", []string{"-o", dir, abs, "--run", "nosuch"}, 1, "нет функции nosuch"},
		{"неверное число аргументов", []string{"-o", dir, abs, "--run", "abs"}, 1, "параметров: 1"},
		{"несовместимый тип аргумента", []string{"-o", dir, abs, "--run", "abs", "[1,2]"}, 1, "ожидался int"},
		{"нечисловой аргумент", []string{"-o", dir, abs, "--run", "abs", "x"}, 1, "ожидалось число"},
		{"успех", []string{"-o", dir, abs, "--run", "abs", "-7"}, 0, "abs(-7) = 7"},
		{"исключение времени выполнения",
			[]string{"-o", dir, filepath.Join(examplesDir, "step11/good_assert_assume.funny"), "--run", "safe_div", "1", "0"},
			1, "safe_div(1, 0) → исключение: деление на ноль"},
		{"main без параметров", []string{"-o", dir, filepath.Join(examplesDir, "step01/good_basic.funny")}, 0, "main() = 7"},
		{"--no-run", []string{"-o", dir, abs, "--no-run"}, 0, "нечего выполнять"},
		{"-O0", []string{"-O0", "-o", dir, abs, "--run", "abs", "-7"}, 0, "abs(-7) = 7"},
		{"имя класса из имени файла", []string{"-o", dir, filepath.Join(examplesDir, "step07/growarray.funny")}, 0, "growarray.class"},
	}
	for _, c := range cases {
		code, out := cli(t, c.args...)
		if code != c.code || !strings.Contains(out, c.want) {
			t.Errorf("%s: код %d, вывод:\n%s\nожидалось: код %d и текст %q", c.name, code, out, c.code, c.want)
		}
	}
	for _, f := range []string{"good_if_basic.j", "good_if_basic.class", "growarray.class"} {
		if _, err := os.Stat(filepath.Join(dir, f)); err != nil {
			t.Errorf("не создан %s", f)
		}
	}
	if class, err := os.ReadFile(filepath.Join(dir, "growarray.class")); err != nil || !bytes.HasPrefix(class, []byte{0xCA, 0xFE, 0xBA, 0xBE}) {
		t.Error("growarray.class — не class-файл JVM")
	}
}

// TestClassFile — JDK разбирает собранный class-файл (javap -v): класс public final, у каждой функции метод public static с тем же именем.
func TestClassFile(t *testing.T) {
	javap := filepath.Join(filepath.Dir(mustJava(t)), "javap")
	if _, err := os.Stat(javap); err != nil {
		t.Skip("нет javap рядом с java: " + javap)
	}
	src, err := os.ReadFile(filepath.Join(examplesDir, "step14/good_minmax_normalize.funny"))
	if err != nil {
		t.Fatal(err)
	}
	funs, err := compile(string(src), true)
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	class, err := assemble(genJasmin("Check", funs, nil))
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "Check.class"), class, 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(javap, "-v", "-cp", dir, "Check").CombinedOutput()
	if err != nil {
		t.Fatalf("javap: %v\n%s", err, out)
	}
	for _, want := range []string{"ACC_PUBLIC, ACC_FINAL", "public static int[] minmax(",
		"public static ImmutableIntArray normalize(", "public static void main(java.lang.String[])"} {
		if !strings.Contains(string(out), want) {
			t.Errorf("в классе нет %q:\n%s", want, out)
		}
	}
}

// TestDeterministic — повторная сборка того же модуля дает те же байты class-файла.
func TestDeterministic(t *testing.T) {
	src, err := os.ReadFile(filepath.Join(examplesDir, "step14/good_minmax_normalize.funny"))
	if err != nil {
		t.Fatal(err)
	}
	var prev []byte
	for i := 0; i < 3; i++ {
		funs, err := compile(string(src), true)
		if err != nil {
			t.Fatal(err)
		}
		class, err := assemble(genJasmin("Det", funs, nil))
		if err != nil {
			t.Fatal(err)
		}
		if i > 0 && !bytes.Equal(class, prev) {
			t.Fatal("class-файлы различаются между сборками")
		}
		prev = class
	}
}

// TestTimeout — зацикленная программа снимается по -timeout.
func TestTimeout(t *testing.T) {
	mustJava(t)
	dir := t.TempDir()
	src := filepath.Join(dir, "hang.funny")
	hang := "main() returns r:int uses q:int { while (1 == 1) { r = q + 1; } }"
	if err := os.WriteFile(src, []byte(hang), 0o644); err != nil {
		t.Fatal(err)
	}
	jar, err := filepath.Abs(runtimeJar)
	if err != nil {
		t.Fatal(err)
	}
	code, out := cli(t, "-timeout", "2s", "-cp", jar, "-o", dir, src, "--run", "main")
	if code != 1 {
		t.Fatalf("код выхода %d, ожидался 1\n%s", code, out)
	}
	for _, want := range []string{"собрано:", "превышено время исполнения"} {
		if !strings.Contains(out, want) {
			t.Errorf("в выводе нет %q:\n%s", want, out)
		}
	}
}
