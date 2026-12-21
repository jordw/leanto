package main

import (
	"fmt"

	"leanto.gen/rt"
	cb "leanto.gen/tests/fixtures/small/fixtures/callbacks"
)

// A host that breaks the callback's type. Generated code must stop with an error; returning is the bug.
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
	bad("string invalid UTF-8", func() any { return cb.Label(func(rt.Nat) string { return "\xff" }, rt.NatOf(1)) })
	bad("string invalid UTF-8 in the middle", func() any { return cb.Label(func(rt.Nat) string { return "a\xc3(b" }, rt.NatOf(1)) })
}
