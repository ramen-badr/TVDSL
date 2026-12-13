package main

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"strconv"
	"strings"
)

func u16(v uint16) []byte { return binary.BigEndian.AppendUint16(nil, v) }

// ---- Константный пул ----

// cpool — константный пул класса JVM; одинаковые записи не дублируются.
type cpool struct {
	buf bytes.Buffer
	n   uint16            // индекс последней записи (0 не используется)
	idx map[string]uint16 // ключ → индекс
}

func newCpool() *cpool { return &cpool{idx: map[string]uint16{}} }

// put добавляет запись с тегом tag, если такой еще не было.
func (c *cpool) put(key string, tag byte, body ...byte) uint16 {
	if i, ok := c.idx[key]; ok {
		return i
	}
	c.n++
	c.idx[key] = c.n
	c.buf.Write(append([]byte{tag}, body...))
	return c.n
}

func (c *cpool) utf8(s string) uint16 {
	return c.put("u"+s, 1, append(u16(uint16(len(s))), s...)...)
}

func (c *cpool) int(v int32) uint16 {
	return c.put(fmt.Sprintf("i%d", v), 3, binary.BigEndian.AppendUint32(nil, uint32(v))...)
}

func (c *cpool) str(s string) uint16 {
	return c.put("s"+s, 8, u16(c.utf8(s))...)
}

func (c *cpool) class(name string) uint16 {
	return c.put("c"+name, 7, u16(c.utf8(name))...)
}

func (c *cpool) nameAndType(name, desc string) uint16 {
	return c.put("n"+name+desc, 12, append(u16(c.utf8(name)), u16(c.utf8(desc))...)...)
}

// member — ссылка на член класса (9 — поле, 10 — метод): «Класс/имя(дескриптор)возврат».
func (c *cpool) member(tag byte, owner, name, desc string) uint16 {
	key := string(tag) + owner + name + desc
	return c.put(key, tag, append(u16(c.class(owner)), u16(c.nameAndType(name, desc))...)...)
}

// ---- Инструкции ----

// Мнемоника → код операции JVM.
var (
	simple = map[string]byte{"nop": 0x00, "aconst_null": 0x01, "iaload": 0x2e, "aaload": 0x32,
		"iastore": 0x4f, "aastore": 0x53, "pop": 0x57, "dup": 0x59, "swap": 0x5f, "iadd": 0x60,
		"isub": 0x64, "imul": 0x68, "idiv": 0x6c, "ineg": 0x74, "ireturn": 0xac, "areturn": 0xb0,
		"return": 0xb1, "arraylength": 0xbe, "athrow": 0xbf}
	branch = map[string]byte{"ifeq": 0x99, "ifne": 0x9a, "iflt": 0x9b, "ifge": 0x9c, "ifgt": 0x9d,
		"ifle": 0x9e, "if_icmpeq": 0x9f, "if_icmpne": 0xa0, "if_icmplt": 0xa1, "if_icmpge": 0xa2,
		"if_icmpgt": 0xa3, "if_icmple": 0xa4, "ifnull": 0xc6, "ifnonnull": 0xc7}
	// работа с переменной: код полной формы и код формы _0 (для номеров 0..3)
	varOps = map[string][2]byte{"iload": {0x15, 0x1a}, "aload": {0x19, 0x2a},
		"istore": {0x36, 0x3b}, "astore": {0x3a, 0x4b}}
	cpOps = map[string]byte{"invokevirtual": 0xb6, "invokespecial": 0xb7, "invokestatic": 0xb8,
		"getstatic": 0xb2, "putstatic": 0xb3, "checkcast": 0xc0, "anewarray": 0xbd,
		"instanceof": 0xc1, "new": 0xbb}
	newarrayType = map[string]byte{"boolean": 4, "char": 5, "float": 6, "double": 7, "byte": 8,
		"short": 9, "int": 10, "long": 11}
	accessFlag = map[string]uint16{"public": 0x0001, "private": 0x0002, "protected": 0x0004,
		"static": 0x0008, "final": 0x0010}
)

// bc — инструкция после разбора строки Jasmin: мнемоника и до двух операндов.
type bc struct{ mn, x, y string }

// parseAccess — сумма флагов доступа из слов модификаторов.
func parseAccess(words []string) uint16 {
	var a uint16
	for _, w := range words {
		a |= accessFlag[w]
	}
	return a
}

// splitMember разбирает «Класс/имя(аргументы)возврат».
func splitMember(s string) (owner, name, desc string, err error) {
	p := strings.IndexByte(s, '(')
	if p < 0 {
		return "", "", "", fmt.Errorf("ассемблер: неверная ссылка на метод %q", s)
	}
	slash := strings.LastIndexByte(s[:p], '/')
	if slash < 0 {
		return "", "", "", fmt.Errorf("ассемблер: неверная ссылка на метод %q", s)
	}
	return s[:slash], s[slash+1 : p], s[p:], nil
}

// insSize — длина инструкции в байтах (константы и переменные берутся кратчайшей формой).
func insSize(b bc) (int, error) {
	switch {
	case simple[b.mn] != 0:
		return 1, nil
	case branch[b.mn] != 0:
		return 3, nil
	case b.mn == "goto" || b.mn == "goto_w":
		return 5, nil // goto всегда кодируется широкой формой goto_w: смещение не переполнится
	case varOps[b.mn] != [2]byte{}:
		n, err := strconv.Atoi(b.x)
		if err != nil || n < 0 || n > 255 {
			return 0, fmt.Errorf("ассемблер: %s: неверный номер переменной %q", b.mn, b.x)
		}
		if n <= 3 {
			return 1, nil
		}
		return 2, nil
	case b.mn == "ldc":
		if strings.HasPrefix(b.x, `"`) {
			return 3, nil
		}
		if _, err := strconv.Atoi(b.x); err != nil {
			return 0, fmt.Errorf("ассемблер: ldc: неверная константа %q", b.x)
		}
		if v, _ := strconv.Atoi(b.x); v >= -1 && v <= 5 {
			return 1, nil
		} else if v >= -128 && v <= 127 {
			return 2, nil
		}
		return 3, nil
	case b.mn == "iinc" || cpOps[b.mn] != 0:
		return 3, nil
	case b.mn == "newarray":
		return 2, nil
	}
	return 0, fmt.Errorf("ассемблер: неизвестная инструкция %q", b.mn)
}

// encode кодирует инструкции метода: первый проход — смещения (по длинам инструкций),
// второй — байты; смещение перехода считается от начала самой инструкции перехода.
func encode(code []bc, labels map[string]int, cp *cpool) ([]byte, error) {
	off := make([]int, len(code)+1)
	for i, b := range code {
		n, err := insSize(b)
		if err != nil {
			return nil, err
		}
		off[i+1] = off[i] + n
	}
	target := func(name string) (int, error) { // смещение метки
		i, ok := labels[name]
		if !ok {
			return 0, fmt.Errorf("ассемблер: нет метки %q", name)
		}
		return off[i], nil
	}
	var out bytes.Buffer
	b1 := func(v ...byte) { out.Write(v) }
	b2 := func(v int) { out.Write(u16(uint16(v))) }
	for i, b := range code {
		switch {
		case simple[b.mn] != 0:
			b1(simple[b.mn])
		case branch[b.mn] != 0, b.mn == "goto", b.mn == "goto_w":
			t, err := target(b.x)
			if err != nil {
				return nil, err
			}
			if d := t - off[i]; b.mn == "goto" || b.mn == "goto_w" {
				b1(0xc8) // goto_w
				out.Write(binary.BigEndian.AppendUint32(nil, uint32(int32(d))))
			} else if d < -32768 || d > 32767 {
				return nil, fmt.Errorf("ассемблер: метод больше 32 КБ: переход на %q не помещается", b.x)
			} else {
				b1(branch[b.mn])
				b2(d)
			}
		case varOps[b.mn] != [2]byte{}:
			n, _ := strconv.Atoi(b.x)
			if n <= 3 {
				b1(varOps[b.mn][1] + byte(n)) // iload_0 … astore_3
			} else {
				b1(varOps[b.mn][0], byte(n))
			}
		case b.mn == "ldc":
			if strings.HasPrefix(b.x, `"`) {
				b1(0x13) // ldc_w: строка из пула
				b2(int(cp.str(strings.Trim(b.x, `"`))))
				break
			}
			v, _ := strconv.Atoi(b.x)
			switch {
			case v >= -1 && v <= 5:
				b1(byte(v + 3)) // iconst_m1 … iconst_5
			case v >= -128 && v <= 127:
				b1(0x10, byte(int8(v))) // bipush
			case v >= -32768 && v <= 32767:
				b1(0x11) // sipush
				b2(v)
			default:
				b1(0x13) // ldc_w: целое из пула
				b2(int(cp.int(int32(v))))
			}
		case b.mn == "iinc":
			n, _ := strconv.Atoi(b.x)
			d, _ := strconv.Atoi(b.y)
			b1(0x84, byte(n), byte(int8(d)))
		case b.mn == "newarray":
			t, ok := newarrayType[b.x]
			if !ok {
				return nil, fmt.Errorf("ассемблер: newarray: неверный тип %q", b.x)
			}
			b1(0xbc, t)
		case cpOps[b.mn] != 0:
			b1(cpOps[b.mn])
			switch b.mn {
			case "invokevirtual", "invokespecial", "invokestatic":
				owner, name, desc, err := splitMember(b.x)
				if err != nil {
					return nil, err
				}
				b2(int(cp.member(10, owner, name, desc)))
			case "getstatic", "putstatic":
				slash := strings.LastIndexByte(b.x, '/')
				if slash < 0 {
					return nil, fmt.Errorf("ассемблер: неверная ссылка на поле %q", b.x)
				}
				b2(int(cp.member(9, b.x[:slash], b.x[slash+1:], b.y)))
			default: // checkcast, anewarray, instanceof, new: тип из пула
				b2(int(cp.class(b.x)))
			}
		default:
			return nil, fmt.Errorf("ассемблер: неизвестная инструкция %q", b.mn)
		}
	}
	return out.Bytes(), nil
}

// assemble — собственный ассемблер: текст на Jasmin (подмножество, которое порождает genJasmin)
// → файл класса JVM. Версия класса 49.0 (Java 5): такие классы проверяются верификатором
// выводом типов, поэтому таблица кадров StackMapTable не нужна.
func assemble(src string) ([]byte, error) {
	cp := newCpool()
	var methods, body bytes.Buffer
	var code []bc
	labels := map[string]int{}
	var acc uint16
	var name, desc string
	stack, locals, nm := 0, 0, 0
	clsName, super := "", "java/lang/Object"
	for _, line := range strings.Split(src, "\n") {
		line = strings.TrimSpace(line)
		if line == "" || strings.HasPrefix(line, ";") {
			continue
		}
		if strings.HasPrefix(line, ".") { // директива
			f := strings.Fields(line)
			switch f[0] {
			case ".source":
			case ".class":
				clsName = f[len(f)-1]
			case ".super":
				super = f[1]
			case ".method":
				sig := f[len(f)-1] // «имя(аргументы)возврат»
				p := strings.IndexByte(sig, '(')
				acc, name, desc = parseAccess(f[1:len(f)-1]), sig[:p], sig[p:]
				code, stack, locals = nil, 0, 0
			case ".limit":
				n, _ := strconv.Atoi(f[2])
				if f[1] == "stack" {
					stack = n
				} else {
					locals = n
				}
			case ".end":
				b, err := encode(code, labels, cp)
				if err != nil {
					return nil, fmt.Errorf("%s: %w", name, err)
				}
				body.Reset()
				body.Write(u16(uint16(stack)))  // max_stack
				body.Write(u16(uint16(locals))) // max_locals
				body.Write(binary.BigEndian.AppendUint32(nil, uint32(len(b))))
				body.Write(b)
				body.Write([]byte{0, 0, 0, 0}) // нет ни exception_table, ни атрибутов
				methods.Write(u16(acc))
				methods.Write(u16(cp.utf8(name)))
				methods.Write(u16(cp.utf8(desc)))
				methods.Write([]byte{0, 1}) // у метода один атрибут — Code
				methods.Write(u16(cp.utf8("Code")))
				methods.Write(binary.BigEndian.AppendUint32(nil, uint32(body.Len())))
				methods.Write(body.Bytes())
				nm++
			default:
				return nil, fmt.Errorf("ассемблер: неизвестная директива %q", f[0])
			}
			continue
		}
		// метка — слово без пробелов до «:» (двоеточия внутри строковых литералов не считаются)
		if k := strings.IndexByte(line, ':'); k >= 0 && !strings.ContainsAny(line[:k], " \t\"") {
			labels[line[:k]] = len(code)
			line = strings.TrimSpace(line[k+1:])
			if line == "" {
				continue
			}
		}
		b := bc{}
		if sp := strings.IndexByte(line, ' '); sp < 0 {
			b.mn = line
		} else if rest := strings.TrimSpace(line[sp+1:]); strings.HasPrefix(rest, `"`) {
			b.mn, b.x = line[:sp], rest // строковый литерал целиком
		} else {
			b.mn = line[:sp]
			if f := strings.Fields(strings.TrimSpace(line[sp+1:])); len(f) > 1 {
				b.x, b.y = f[0], f[1]
			} else {
				b.x = f[0]
			}
		}
		code = append(code, b)
	}
	if clsName == "" {
		return nil, fmt.Errorf("ассемблер: нет директивы .class")
	}
	var out bytes.Buffer
	out.Write([]byte{0xCA, 0xFE, 0xBA, 0xBE})
	out.Write([]byte{0, 0, 0, 49}) // minor 0, major 49
	out.Write(u16(cp.n + 1))
	out.Write(cp.buf.Bytes())
	out.Write(u16(0x0031)) // public final — так требует ABI проекта
	out.Write(u16(cp.class(clsName)))
	out.Write(u16(cp.class(super)))
	out.Write([]byte{0, 0, 0, 0}) // интерфейсов и полей нет
	out.Write(u16(uint16(nm)))
	out.Write(methods.Bytes())
	out.Write([]byte{0, 0}) // атрибутов класса нет
	return out.Bytes(), nil
}
