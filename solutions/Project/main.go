package main

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"time"
)

const usage = `funnyc — компилятор Funny в байт-код JVM

Использование:
  funnyc [опции] файл.funny [--run имя аргументы...]

Опции:
  -o каталог    куда писать .j и .class (по умолчанию — рядом с исходником)
  -O0           отключить оптимизации IR
  -java путь    исполняемый файл java (по умолчанию: FUNNY_JAVA, JAVA_HOME, java_home, установленные JDK, PATH)
  -cp путь      funny-runtime.jar (по умолчанию ищется от каталога исходника вверх)
  -timeout 30s  предел времени одного запуска на JVM
  -v            подробный вывод
  --run         после сборки исполнить функцию с аргументами (числа или [1,2,3]) и напечатать результат
  --no-run      не запускать main, даже если она есть
`

// className — имя класса по имени файла: должно быть допустимым именем в JVM и не подменять класс рантайма.
func className(file string) string {
	base := strings.TrimSuffix(filepath.Base(file), filepath.Ext(file))
	var b strings.Builder
	for _, r := range base {
		switch {
		case r >= '0' && r <= '9', r >= 'A' && r <= 'Z', r >= 'a' && r <= 'z', r == '_':
			b.WriteRune(r)
		default:
			b.WriteByte('_')
		}
	}
	cls := b.String()
	if cls == "" {
		return "Funny"
	}
	if cls[0] >= '0' && cls[0] <= '9' {
		cls = "F" + cls
	}
	if cls == runtime {
		cls += "Module"
	}
	return cls
}

// findJava — исполняемый файл java: ключ -java, FUNNY_JAVA, JAVA_HOME, java_home, установленные JDK (новые первыми), PATH.
func findJava(explicit string) (string, error) {
	var cand []string
	for _, c := range []string{explicit, os.Getenv("FUNNY_JAVA")} {
		if c != "" {
			cand = append(cand, c)
		}
	}
	if h := os.Getenv("JAVA_HOME"); h != "" {
		cand = append(cand, filepath.Join(h, "bin", "java"))
	}
	if out, err := exec.Command("/usr/libexec/java_home").Output(); err == nil {
		cand = append(cand, filepath.Join(strings.TrimSpace(string(out)), "bin", "java"))
	}
	jdks, _ := filepath.Glob("/Library/Java/JavaVirtualMachines/*/Contents/Home/bin/java")
	sort.Sort(sort.Reverse(sort.StringSlice(jdks)))
	cand = append(append(cand, jdks...), "java")
	for _, c := range cand {
		if out, err := exec.Command(c, "-version").CombinedOutput(); err == nil && strings.Contains(string(out), `"`) {
			return c, nil
		}
	}
	return "", errors.New("не найден java: укажите -java /путь/к/bin/java или JAVA_HOME")
}

// findRuntime — funny-runtime.jar: ключ -cp, переменная FUNNY_RUNTIME, затем поиск от каталога исходника вверх по дереву.
func findRuntime(explicit, srcDir string) (string, error) {
	if explicit != "" {
		return explicit, nil
	}
	if e := os.Getenv("FUNNY_RUNTIME"); e != "" {
		return e, nil
	}
	if abs, err := filepath.Abs(srcDir); err == nil {
		srcDir = abs
	}
	for d := srcDir; ; d = filepath.Dir(d) {
		for _, rel := range []string{"funny-runtime.jar", "runtime/funny-runtime.jar", "project/runtime/funny-runtime.jar"} {
			if st, err := os.Stat(filepath.Join(d, rel)); err == nil && !st.IsDir() {
				return filepath.Join(d, rel), nil
			}
		}
		if filepath.Dir(d) == d {
			break
		}
	}
	return "", errors.New("не найден funny-runtime.jar: укажите -cp путь (файл лежит в project/runtime/)")
}

// Тексты исключений времени выполнения — те же, что в интерпретаторе.
var exceptions = map[string]string{
	"ArithmeticException":            "деление на ноль",
	"ArrayIndexOutOfBoundsException": "выход за границы массива",
	"OutOfMemoryError":               "нехватка памяти",
	"StackOverflowError":             "слишком глубокая рекурсия",
}

// exception — текст исключения по первой строке трассы JVM:
func exception(trace string) string {
	line, _, _ := strings.Cut(trace, "\n")
	_, rest, ok := strings.Cut(line, `in thread "main" `)
	if !ok {
		return "ошибка запуска JVM: " + line
	}
	name, msg, _ := strings.Cut(rest, ": ")
	if k := strings.LastIndexByte(name, '.'); k >= 0 {
		name = name[k+1:]
	}
	if text, ok := exceptions[name]; ok {
		return text
	}
	if msg != "" {
		return name + ": " + msg
	}
	return name
}

// runTimeout — предел времени одного запуска на JVM: зацикленная программа не повесит запуск.
var runTimeout = 30 * time.Second

// execute — запускает собранный класс на JVM; возвращает строку результата (stdout) либо текст.
func execute(java, jar, dir, cls string) (out, exc string, err error) {
	var trace bytes.Buffer
	ctx, cancel := context.WithTimeout(context.Background(), runTimeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, java, "-cp", dir+string(os.PathListSeparator)+jar, cls)
	cmd.Stderr = &trace
	stdout, err := cmd.Output()
	if ctx.Err() != nil {
		return "", "превышено время исполнения", nil
	}
	if err == nil {
		return strings.TrimSpace(string(stdout)), "", nil
	}
	var ee *exec.ExitError
	if errors.As(err, &ee) {
		return "", exception(trace.String()), nil
	}
	return "", "", fmt.Errorf("не удалось запустить %s: %v", java, err)
}

// parseRun — вызов из --run: находит функцию, проверяет число и типы аргументов.
func parseRun(funs []function, name string, args []string) (*runCall, error) {
	call := &runCall{}
	for i := range funs {
		if funs[i].name == name {
			call.f = &funs[i]
		}
	}
	if call.f == nil {
		return nil, fmt.Errorf("в модуле нет функции %s", name)
	}
	if len(args) != call.f.npar {
		return nil, fmt.Errorf("у функции %s параметров: %d, передано: %d", name, call.f.npar, len(args))
	}
	for k, a := range args {
		arg := runArg{arr: strings.HasPrefix(a, "[")}
		for _, t := range strings.Split(strings.Trim(a, "[]"), ",") {
			if arg.arr && t == "" {
				continue
			}
			v, err := strconv.Atoi(strings.TrimSpace(t))
			if err != nil || (arg.arr && !strings.HasSuffix(a, "]")) {
				return nil, fmt.Errorf("аргумент %d: %q — ожидалось число или массив вида [1,2,3]", k+1, a)
			}
			arg.vals = append(arg.vals, v)
		}
		kind := "int"
		if call.f.isarr[k] {
			kind = "int[]"
		}
		if arg.arr != call.f.isarr[k] {
			return nil, fmt.Errorf("аргумент %d: ожидался %s", k+1, kind)
		}
		call.args = append(call.args, arg)
	}
	return call, nil
}

// run — работа командной строки; возвращает код выхода.
func run(args []string) int {
	srcFile, outDir, javaX, cpX, runName, timeoutS := "", "", "", "", "", ""
	var runArgs []string
	optimize, verbose, noRun := true, false, false
	usageErr := func(format string, arg ...any) int {
		fmt.Fprintf(os.Stderr, "funnyc: "+format+"\n"+usage, arg...)
		return 2
	}
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "--run":
			if i+1 >= len(args) {
				return usageErr("после --run нужно имя функции")
			}
			runName, runArgs = args[i+1], args[i+2:]
			i = len(args)
		case a == "--no-run":
			noRun = true
		case a == "-O0":
			optimize = false
		case a == "-v":
			verbose = true
		case a == "-o", a == "-java", a == "-cp", a == "-timeout": // ключ со значением в следующем аргументе
			if i+1 >= len(args) {
				return usageErr("у ключа %s нет значения", a)
			}
			i++
			switch a {
			case "-o":
				outDir = args[i]
			case "-java":
				javaX = args[i]
			case "-timeout":
				timeoutS = args[i]
			default:
				cpX = args[i]
			}
		case a == "-h" || a == "--help":
			fmt.Print(usage)
			return 0
		case strings.HasPrefix(a, "-"):
			return usageErr("неизвестный ключ %s", a)
		default:
			if srcFile != "" {
				return usageErr("обрабатывается один файл за запуск")
			}
			srcFile = a
		}
	}
	runTimeout = 30 * time.Second
	if d, err := time.ParseDuration(timeoutS); timeoutS != "" && (err != nil || d <= 0) {
		return usageErr("неверное значение -timeout %s — например 10s", timeoutS)
	} else if timeoutS != "" {
		runTimeout = d
	}
	if srcFile == "" {
		fmt.Fprint(os.Stderr, "funnyc: не задан файл программы\n"+usage)
		return 2
	}
	fail := func(err error) int {
		fmt.Fprintln(os.Stderr, "funnyc: "+err.Error())
		return 1
	}
	data, err := os.ReadFile(srcFile)
	if err != nil {
		return fail(err)
	}
	funs, err := compile(string(data), optimize)
	if err != nil { // диагностика front-end: каждая строка с именем файла
		for _, line := range strings.Split(err.Error(), "\n") {
			fmt.Fprintf(os.Stderr, "%s: %s\n", srcFile, line)
		}
		return 1
	}
	var rc *runCall
	if runName != "" {
		if rc, err = parseRun(funs, runName, runArgs); err != nil {
			return fail(err)
		}
	} else if !noRun {
		for i := range funs {
			if funs[i].name == "main" && funs[i].npar == 0 {
				rc = &runCall{f: &funs[i]}
			}
		}
	}
	cls := className(srcFile)
	jasmin := genJasmin(cls, funs, rc)
	class, err := assemble(jasmin)
	if err != nil {
		return fail(err)
	}
	if outDir == "" {
		outDir = filepath.Dir(srcFile)
	}
	if err = os.MkdirAll(outDir, 0o755); err != nil {
		return fail(err)
	}
	if err = os.WriteFile(filepath.Join(outDir, cls+".j"), []byte(jasmin), 0o644); err != nil {
		return fail(err)
	}
	classFile := filepath.Join(outDir, cls+".class")
	if err = os.WriteFile(classFile, class, 0o644); err != nil {
		return fail(err)
	}
	fmt.Printf("собрано: %s, %s\n", classFile, filepath.Join(outDir, cls+".j"))
	if rc == nil {
		fmt.Println("функции main без параметров нет — нечего выполнять; запуск: funnyc файл.funny --run имя аргументы")
		return 0
	}
	java, err := findJava(javaX)
	if err != nil {
		return fail(err)
	}
	jar, err := findRuntime(cpX, filepath.Dir(srcFile))
	if err != nil {
		return fail(err)
	}
	echo := rc.f.name + "(" + strings.Join(runArgs, ", ") + ")"
	if verbose {
		fmt.Printf("запуск: %s -cp %s%c%s %s\n", java, outDir, os.PathListSeparator, jar, cls)
	}
	out, exc, err := execute(java, jar, outDir, cls)
	if err != nil {
		return fail(err)
	}
	if exc != "" {
		fmt.Printf("%s → исключение: %s\n", echo, exc)
		return 1
	}
	fmt.Printf("%s = %s\n", echo, out)
	return 0
}

func main() { os.Exit(run(os.Args[1:])) }
