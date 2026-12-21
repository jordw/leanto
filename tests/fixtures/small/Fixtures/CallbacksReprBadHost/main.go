package main

import (
	"fmt"

	cb "leanto.gen/tests/fixtures/small/fixtures/callbacksrepr"
)

// A host that returns a value outside the callback's type. Generated code must stop with an error; returning is the bug.
// (Go's integer types hold only their own values; a rune and a string can still be outside Unicode.)
func bad(name string, run func() any) {
	defer func() {
		if recover() != nil {
			fmt.Printf("ok %s: error\n", name)
		}
	}()
	r := run()
	fmt.Printf("WRONG %s: returned %v\n", name, r)
}

func main() {
	bad("char a lone surrogate", func() any { return cb.ViaChar(func(rune) rune { return 0xD800 }, 97) })
	bad("char beyond Unicode", func() any { return cb.ViaChar(func(rune) rune { return 0x110000 }, 97) })
	bad("char negative", func() any { return cb.ViaChar(func(rune) rune { return -1 }, 97) })
	bad("string invalid UTF-8", func() any { return cb.ViaStr(func(string) string { return "\xff" }, "") })
	bad("string a surrogate's UTF-8 bytes", func() any { return cb.ViaStr(func(string) string { return "\xed\xa0\x80" }, "") })
}
