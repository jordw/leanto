// What isn't one of an argument's values is refused, by the function's and the argument's name; what is one is let through.
package main

import (
	"fmt"
	"os"
	"strings"

	"leanto.gen/rt"
	api "leanto.gen/tests/fixtures/machine/refuses"
)

var wrong, through, refused int

// call is what f panics with, and whether it does.
func call(f func()) (said any) {
	defer func() { said = recover() }()
	f()
	return nil
}
func good[T any](f func(T) rt.Nat, vs ...T) {
	for _, v := range vs {
		if e := call(func() { f(v) }); e != nil {
			fmt.Printf("refused %#v: %v\n", v, e)
			wrong++
		} else {
			through++
		}
	}
}
func bad[T any](name string, f func(T) rt.Nat, vs ...T) {
	for _, v := range vs {
		e := call(func() { f(v) })
		if s, ok := e.(string); !ok || !strings.HasPrefix(s, name+": x: expected ") {
			fmt.Printf("%s(%#v): %v\n", name, v, e)
			wrong++
		} else {
			refused++
		}
	}
}
func to[T any](v T) *T { return &v }

func main() {
	const half, late, fraud = "a\xed\xa0\x80", api.ReasonLate, api.Reason(2)
	n, note := rt.NatOf(1), "x"
	line := func(sku string, note *string) api.Line { return api.Line{Sku: sku, Qty: n, Note: note} }
	send := func(to string, ls ...api.Line) api.Action {
		return api.ActionSend{To: rt.PairOf(to, uint8(1)), Lines: ls}
	}
	node := func(r api.Reason, left *rt.Map[rt.Nat, api.Reason]) *rt.Map[rt.Nat, api.Reason] {
		return &rt.Map[rt.Nat, api.Reason]{Size: n, Key: n, Val: r, Left: left}
	}
	good(api.OnStr, "", "aé😀")
	bad("OnStr", api.OnStr, half, "\xff", "a\xc3")
	good(api.OnChar, 0, 0x10ffff, 0xe000)
	bad("OnChar", api.OnChar, -1, 0xd800, 0xdfff, 0x110000)
	good(api.OnReason, api.ReasonBroken, late)
	bad("OnReason", api.OnReason, fraud, 255)
	good(api.OnLine, line("a", nil), line("a", &note))
	bad("OnLine", api.OnLine, line(half, nil), line("a", to(half)))
	good[api.Action](api.OnAction, api.ActionNothing{}, api.ActionRefund{Cents: n, Reason: late}, send("a"), send("a", line("a", nil), line("b", nil)))
	bad[api.Action]("OnAction", api.OnAction, nil, api.ActionRefund{Cents: n, Reason: fraud}, send(half), send("a", line("a", nil), line(half, nil)), &api.ActionRefund{Cents: n, Reason: late})
	good(api.OnPair, rt.PairOf(n, late))
	bad("OnPair", api.OnPair, rt.PairOf(n, fraud))
	good(api.OnArray, nil, []api.Reason{late, late})
	bad("OnArray", api.OnArray, []api.Reason{fraud}, []api.Reason{late, late, fraud})
	good(api.OnMap, nil, node(late, node(late, nil)))
	bad("OnMap", api.OnMap, node(fraud, nil), node(late, node(fraud, nil)))
	if e := call(func() { api.OnTwo(n, fraud) }); e != "OnTwo: y: expected one of ReasonBroken, ReasonLate" {
		fmt.Println("OnTwo:", e)
		wrong++
	}
	many := make([]api.Reason, 300000)
	good(api.OnArray, many)
	fmt.Printf("refuses: go: %d let through, %d refused\n", through, refused)
	if wrong > 0 {
		os.Exit(1)
	}
}
