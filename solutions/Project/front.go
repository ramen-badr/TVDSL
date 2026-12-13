package main

/*
#cgo CFLAGS: -std=gnu99 -O2 -Wno-unused-function -DFUNNY_LIB -I${SRCDIR}/../HW01
#include <stdlib.h>
#include "front.h"
*/
import "C"

import (
	"fmt"
	"strings"
	"unsafe"
)

// Виды инструкций IR (те же значения, что FKind во front.h).
const (
	iNone   = C.F_NONE
	iLabel  = C.F_LABEL
	iCopy   = C.F_COPY
	iBin    = C.F_BIN
	iUn     = C.F_UN
	iLoad   = C.F_LOAD
	iUpdate = C.F_UPDATE
	iIf     = C.F_IF
	iGoto   = C.F_GOTO
	iCall   = C.F_CALL
	iRet    = C.F_RET
)

// Инструкция IR в виде, удобном для кодогенерации. Операнд — номер переменной (>= 0) или константа (< 0).
type instr struct {
	kind      C.FKind
	lab, dst  int
	a, b, c   int
	op, fn    string
	res, args []int
}

// Функция после IR: сигнатура, типы переменных и тело. Номера переменных — это слоты JVM: параметры 0..npar-1, возвраты npar..npar+nret-1, затем локальные и временные.
type function struct {
	name       string
	npar, nret int
	isarr      []bool // isarr[v]: переменная v имеет тип int[]
	body       []instr
}

// nvar — число переменных функции (= число занятых слотов JVM).
func (f *function) nvar() int { return len(f.isarr) }

// compile разбирает и проверяет программу, строит IR (с оптимизациями или без) и перекладывает его из структур C в структуры Go.
func compile(src string, optimize bool) ([]function, error) {
	csrc := C.CString(src)
	defer C.free(unsafe.Pointer(csrc))
	opts := C.int(0)
	if optimize {
		opts = 1
	}
	kind := C.funny_compile(csrc, C.size_t(len(src)), opts)
	if kind != C.F_OK {
		return nil, fmt.Errorf("%s", strings.TrimSpace(C.GoString(C.funny_diag())))
	}
	funs := make([]function, int(C.funny_nfun()))
	for fi := range funs {
		f := C.funny_fun(C.int(fi))
		fn := &funs[fi]
		fn.name, fn.npar, fn.nret = C.GoString(f.name), int(f.npar), int(f.nret)
		arr := unsafe.Slice(f.isarr, int(f.nvar))
		for _, a := range arr {
			fn.isarr = append(fn.isarr, a != 0)
		}
		body := unsafe.Slice(f.ins, int(f.nins))
		for i := range body {
			p := &body[i]
			in := instr{kind: p.kind, lab: int(p.lab), dst: int(p.dst), a: int(p.a), b: int(p.b), c: int(p.c),
				op: C.GoString(p.op), fn: C.GoString(p.fn)}
			for k := 0; k < int(p.nres); k++ {
				in.res = append(in.res, int(p.res[k]))
			}
			for k := 0; k < int(p.nargs); k++ {
				in.args = append(in.args, int(p.args[k]))
			}
			fn.body = append(fn.body, in)
		}
	}
	return funs, nil
}

// konst — значение константы-операнда IR.
func konst(x int) int { return int(C.funny_konst(C.int(x))) }

// interpret исполняет последний скомпилированный модуль интерпретатором IR.
func interpret(spec string) string {
	cspec := C.CString(spec)
	defer C.free(unsafe.Pointer(cspec))
	buf := (*C.char)(C.malloc(1 << 16))
	defer C.free(unsafe.Pointer(buf))
	C.funny_run(cspec, buf)
	return C.GoString(buf)
}

// selftest — встроенные тесты; возвращает число проваленных.
func selftest() int { return int(C.funny_selftest()) }

// testFiles — прогон файлов примеров с ожиданием по имени (good_* — без ошибок, bad_* — с ошибками).
func testFiles(paths []string, silent bool) int {
	cp := make([]*C.char, len(paths))
	for i, p := range paths {
		cp[i] = C.CString(p)
		defer C.free(unsafe.Pointer(cp[i]))
	}
	q := C.int(0)
	if silent {
		q = 1
	}
	return int(C.funny_test_files(C.int(len(cp)), &cp[0], q))
}
