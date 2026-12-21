package main

import (
	"fmt"
	"strings"

	"leanto.gen/rt"
	no "leanto.gen/tests/fixtures/small/fixtures/nestedoption"
)

func show(x **rt.Nat) string {
	if x == nil {
		return "none"
	}
	if *x == nil {
		return "some none"
	}
	return fmt.Sprintf("some (some %v)", **x)
}

func showList(x **[]string) string {
	if x == nil {
		return "none"
	}
	if *x == nil {
		return "some none"
	}
	return fmt.Sprintf("some (some [%s])", strings.Join(**x, ","))
}

func main() {
	// none, some none, some (some 5): three different values, none of them collapsed
	inputs := []**rt.Nat{nil, rt.Some[*rt.Nat](nil), rt.Some(rt.Some(rt.NatOf(5)))}
	for _, x := range inputs {
		fmt.Printf("%v %s\n", no.Code(no.Keep(x)), show(no.Keep(x)))
	}
	for _, k := range []uint64{0, 1, 2} {
		fmt.Println(showList(no.Wrap([]string{"a", "b"}, rt.NatOf(k))))
	}
}
