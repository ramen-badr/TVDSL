package main

import (
	"fmt"
	"strings"
)

// Типы Funny в дескрипторах JVM: int → I, int[] → ImmutableIntArray из рантайма.
const (
	arrType   = "LImmutableIntArray;"
	tupleType = "[Ljava/lang/Object;" // кортеж возвратов, если среди них есть массив
	runtime   = "ImmutableIntArray"   // внутреннее имя класса рантайма
)

// Арифметика и сравнения IR → инструкции JVM (для сравнения ниже порождается 0 или 1).
var (
	arith = map[string]string{"+": "iadd", "-": "isub", "*": "imul", "/": "idiv"}
	cmps  = map[string]string{"<": "if_icmplt", "<=": "if_icmple", ">": "if_icmpgt", ">=": "if_icmpge", "==": "if_icmpeq", "!=": "if_icmpne"}
)

// Аргумент вызова для точки входа: число или массив чисел.
type runArg struct {
	arr  bool
	vals []int
}

// Вызов, который выполняет main сгенерированного класса.
type runCall struct {
	f    *function
	args []runArg
}

// Кодогенерация одной функции: накапливает строки Jasmin.
type gen struct {
	buf  strings.Builder
	cls  string
	f    *function
	mods map[string]*function // функции модуля по имени — для дескрипторов вызовов
	nlab int                  // счётчик меток сравнений
}

func (g *gen) line(format string, arg ...any) { fmt.Fprintf(&g.buf, "    "+format+"\n", arg...) }
func (g *gen) label(name string)              { fmt.Fprintf(&g.buf, "%s:\n", name) }

// Загрузка операнда IR на стек: константа либо переменная (число или ссылка на массив).
func (g *gen) load(x int) {
	if x < 0 {
		g.line("ldc %d", konst(x))
	} else if g.f.isarr[x] {
		g.line("aload %d", x)
	} else {
		g.line("iload %d", x)
	}
}

// Запись вершины стека в переменную.
func (g *gen) store(x int) {
	if g.f.isarr[x] {
		g.line("astore %d", x)
	} else {
		g.line("istore %d", x)
	}
}

// Дескриптор типа значения: int или int[].
func typeDesc(arr bool) string {
	if arr {
		return arrType
	}
	return "I"
}

// Дескриптор параметров метода.
func paramsDesc(f *function) string {
	var b strings.Builder
	for k := 0; k < f.npar; k++ {
		b.WriteString(typeDesc(f.isarr[k]))
	}
	return "(" + b.String() + ")"
}

// Кортеж возвратов содержит массив: он представляется Object[], иначе int[].
func tupleIsObjects(f *function) bool {
	for k := 0; k < f.nret; k++ {
		if f.isarr[f.npar+k] {
			return true
		}
	}
	return false
}

// Дескриптор возврата метода: одно значение — его тип; кортеж — int[] фиксированной длины.
func retDesc(f *function) string {
	if f.nret == 1 {
		return typeDesc(f.isarr[f.npar])
	}
	if tupleIsObjects(f) {
		return tupleType
	}
	return "[I"
}

// Одна инструкция IR. Метки IR — L<n>, метки сравнений — C<n>t / C<n>e (не пересекаются).
func (g *gen) ins(in *instr) {
	switch in.kind {
	case iLabel:
		g.label(fmt.Sprintf("L%d", in.lab))
	case iCopy:
		g.load(in.a)
		g.store(in.dst)
	case iBin:
		if op, ok := arith[in.op]; ok {
			g.load(in.a)
			g.load(in.b)
			g.line(op)
		} else {
			t, e := fmt.Sprintf("C%dt", g.nlab), fmt.Sprintf("C%de", g.nlab)
			g.nlab++
			g.load(in.a)
			g.load(in.b)
			g.line("%s %s", cmps[in.op], t)
			g.line("ldc 0")
			g.line("goto %s", e)
			g.label(t)
			g.line("ldc 1")
			g.label(e)
		}
		g.store(in.dst)
	case iUn:
		g.load(in.a)
		if in.op == "-" {
			g.line("ineg")
		} else {
			g.line("invokevirtual %s/length()I", runtime)
		}
		g.store(in.dst)
	case iLoad:
		g.load(in.a)
		g.load(in.b)
		g.line("invokevirtual %s/get(I)I", runtime)
		g.store(in.dst)
	case iUpdate:
		g.load(in.a)
		g.load(in.b)
		g.load(in.c)
		g.line("invokevirtual %s/with(II)%s", runtime, arrType)
		g.store(in.dst)
	case iIf:
		g.load(in.a)
		g.line("ifne L%d", in.lab)
	case iGoto:
		g.line("goto L%d", in.lab)
	case iCall:
		g.call(in)
	case iRet:
		g.ret(in)
	}
}

// Вызов: аргументы слева направо, invokestatic, затем один результат — в переменную, кортеж — распаковка по элементам.
func (g *gen) call(in *instr) {
	c := g.mods[in.fn]
	for _, a := range in.args {
		g.load(a)
	}
	g.line("invokestatic %s/%s%s%s", g.cls, c.name, paramsDesc(c), retDesc(c))
	if len(in.res) == 1 {
		g.store(in.res[0])
		return
	}
	t := g.f.nvar()
	g.line("astore %d", t)
	objs := tupleIsObjects(c)
	for k, v := range in.res {
		g.line("aload %d", t)
		g.line("ldc %d", k)
		if objs {
			g.line("aaload")
			if g.f.isarr[v] {
				g.line("checkcast %s", runtime)
			} else {
				g.line("checkcast java/lang/Integer")
				g.line("invokevirtual java/lang/Integer/intValue()I")
			}
		} else {
			g.line("iaload")
		}
		g.store(v)
	}
}

// Возврат: одно значение — ireturn/areturn; кортеж — массив в порядке returns.
func (g *gen) ret(in *instr) {
	f := g.f
	if f.nret == 1 {
		g.load(in.args[0])
		if f.isarr[f.npar] {
			g.line("areturn")
		} else {
			g.line("ireturn")
		}
		return
	}
	t, objs := f.nvar(), tupleIsObjects(f)
	g.line("ldc %d", f.nret)
	if objs {
		g.line("anewarray java/lang/Object")
	} else {
		g.line("newarray int")
	}
	g.line("astore %d", t)
	for k, v := range in.args {
		g.line("aload %d", t)
		g.line("ldc %d", k)
		g.load(v)
		if objs && !f.isarr[v] {
			g.line("invokestatic java/lang/Integer/valueOf(I)Ljava/lang/Integer;")
		}
		if objs {
			g.line("aastore")
		} else {
			g.line("iastore")
		}
	}
	g.line("aload %d", t)
	g.line("areturn")
}

// Метод JVM для функции Funny: public static с тем же именем.
func genFunction(cls string, mods map[string]*function, f *function) string {
	g := &gen{cls: cls, f: f, mods: mods}
	g.buf.WriteString(fmt.Sprintf(".method public static %s%s%s\n", f.name, paramsDesc(f), retDesc(f)))
	g.line(".limit stack 64")
	g.line(".limit locals %d", f.nvar()+1)
	empty := -1
	for v := f.npar; v < f.nvar(); v++ {
		if !f.isarr[v] {
			g.line("ldc 0")
			g.line("istore %d", v)
			continue
		}
		if empty < 0 {
			g.line("ldc 0")
			g.line("newarray int")
			g.line("invokestatic %s/of([I)%s", runtime, arrType)
			empty = v
		} else {
			g.line("aload %d", empty)
		}
		g.line("astore %d", v)
	}
	for i := range f.body {
		g.ins(&f.body[i])
	}
	if len(f.body) == 0 || f.body[len(f.body)-1].kind != iRet {
		g.line("return")
	}
	g.buf.WriteString(".end method\n\n")
	return g.buf.String()
}

// Метод печати результата в том же формате, что дает интерпретатор.
const showMethod = `
.method private static funny$show(Ljava/lang/Object;)Ljava/lang/String;
    .limit stack 6
    .limit locals 4
    aload 0
    instanceof java/lang/Integer
    ifne Lnum
    aload 0
    instanceof [I
    ifne Lints
    aload 0
    instanceof ImmutableIntArray
    ifne Luarr
    aload 0
    checkcast [Ljava/lang/Object;
    astore 1
    new java/lang/StringBuilder
    dup
    invokespecial java/lang/StringBuilder/<init>()V
    astore 2
    ldc 0
    istore 3
L0: iload 3
    aload 1
    arraylength
    if_icmpge L1
    iload 3
    ifeq L2
    aload 2
    ldc ", "
    invokevirtual java/lang/StringBuilder/append(Ljava/lang/String;)Ljava/lang/StringBuilder;
    pop
L2: aload 2
    aload 1
    iload 3
    aaload
    invokestatic %s/funny$show(Ljava/lang/Object;)Ljava/lang/String;
    invokevirtual java/lang/StringBuilder/append(Ljava/lang/String;)Ljava/lang/StringBuilder;
    pop
    iinc 3 1
    goto L0
L1: aload 2
    invokevirtual java/lang/StringBuilder/toString()Ljava/lang/String;
    areturn
Lnum:
    aload 0
    checkcast java/lang/Integer
    invokevirtual java/lang/Object/toString()Ljava/lang/String;
    areturn
Lints:
    aload 0
    checkcast [I
    astore 1
    new java/lang/StringBuilder
    dup
    invokespecial java/lang/StringBuilder/<init>()V
    astore 2
    ldc 0
    istore 3
L6: iload 3
    aload 1
    arraylength
    if_icmpge L7
    iload 3
    ifeq L8
    aload 2
    ldc ", "
    invokevirtual java/lang/StringBuilder/append(Ljava/lang/String;)Ljava/lang/StringBuilder;
    pop
L8: aload 2
    aload 1
    iload 3
    iaload
    invokevirtual java/lang/StringBuilder/append(I)Ljava/lang/StringBuilder;
    pop
    iinc 3 1
    goto L6
L7: aload 2
    invokevirtual java/lang/StringBuilder/toString()Ljava/lang/String;
    areturn
Luarr:
    aload 0
    checkcast ImmutableIntArray
    astore 1
    new java/lang/StringBuilder
    dup
    invokespecial java/lang/StringBuilder/<init>()V
    astore 2
    aload 2
    ldc "["
    invokevirtual java/lang/StringBuilder/append(Ljava/lang/String;)Ljava/lang/StringBuilder;
    pop
    ldc 0
    istore 3
L3: iload 3
    aload 1
    invokevirtual ImmutableIntArray/length()I
    if_icmpge L4
    iload 3
    ifeq L5
    aload 2
    ldc ", "
    invokevirtual java/lang/StringBuilder/append(Ljava/lang/String;)Ljava/lang/StringBuilder;
    pop
L5: aload 2
    aload 1
    iload 3
    invokevirtual ImmutableIntArray/get(I)I
    invokevirtual java/lang/StringBuilder/append(I)Ljava/lang/StringBuilder;
    pop
    iinc 3 1
    goto L3
L4: aload 2
    ldc "]"
    invokevirtual java/lang/StringBuilder/append(Ljava/lang/String;)Ljava/lang/StringBuilder;
    pop
    aload 2
    invokevirtual java/lang/StringBuilder/toString()Ljava/lang/String;
    areturn
.end method

`

// Точка входа: вызывает функцию с заданными аргументами и печатает результат либо объясняет, что запускать нечего.
func mainMethod(cls string, run *runCall) string {
	g := &gen{cls: cls}
	g.buf.WriteString(".method public static main([Ljava/lang/String;)V\n    .limit stack 24\n    .limit locals 4\n")
	if run == nil {
		g.line("getstatic java/lang/System/out Ljava/io/PrintStream;")
		g.line(`ldc "no main() without parameters; run: funnyc run file.funny --run name args"`)
		g.line("invokevirtual java/io/PrintStream/println(Ljava/lang/String;)V")
		g.line("return\n.end method\n")
		return g.buf.String()
	}
	g.line("getstatic java/lang/System/out Ljava/io/PrintStream;")
	for _, a := range run.args {
		if !a.arr {
			g.line("ldc %d", a.vals[0])
			continue
		}
		g.line("ldc %d", len(a.vals))
		g.line("newarray int")
		g.line("astore 1")
		for i, v := range a.vals {
			g.line("aload 1")
			g.line("ldc %d", i)
			g.line("ldc %d", v)
			g.line("iastore")
		}
		g.line("aload 1")
		g.line("invokestatic %s/of([I)%s", runtime, arrType)
	}
	f := run.f
	g.line("invokestatic %s/%s%s%s", cls, f.name, paramsDesc(f), retDesc(f))
	if f.nret == 1 && !f.isarr[f.npar] {
		g.line("invokestatic java/lang/Integer/valueOf(I)Ljava/lang/Integer;")
	}
	g.line("invokestatic %s/funny$show(Ljava/lang/Object;)Ljava/lang/String;", cls)
	g.line("invokevirtual java/io/PrintStream/println(Ljava/lang/String;)V")
	g.line("return\n.end method\n")
	return g.buf.String()
}

// genJasmin — модуль Funny → текст на ассемблере Jasmin: один public final класс, по public static методу на функцию, метод печати и точка входа main. run — что вызывать из main.
func genJasmin(cls string, funs []function, run *runCall) string {
	mods := make(map[string]*function, len(funs))
	for i := range funs {
		mods[funs[i].name] = &funs[i]
	}
	var b strings.Builder
	fmt.Fprintf(&b, "; Сгенерировано компилятором Funny -> JVM (funnyc); исходник для ассемблера Jasmin.\n"+
		".source funny\n.class public final %s\n.super java/lang/Object\n\n", cls)
	for i := range funs {
		b.WriteString(genFunction(cls, mods, &funs[i]))
	}
	b.WriteString(fmt.Sprintf(showMethod, cls))
	b.WriteString(mainMethod(cls, run))
	return b.String()
}
