package main

import (
	"fmt"

	"leanto.gen/rt"
	cb "leanto.gen/tests/fixtures/small/fixtures/callbacks"
)

// the functions of CallbacksCheck, each counting its calls; the same lines as Answers.lean
var calls = 0

func f(x rt.Nat) rt.Nat { calls++; return x.Mul(rt.NatOf(3)).Add(rt.NatOf(1)) }
func g(a, b rt.Nat) rt.Nat { calls++; return a.Mul(rt.NatOf(10)).Add(b) }
func even(x rt.Nat) bool { calls++; return x.Mod(rt.NatOf(2)).IsZero() }
func name(n rt.Nat) string { calls++; return "n" + n.String() }
func neg(x rt.Int) rt.Int { calls++; return rt.IntOf(7).Sub(x) }

func report(what, value string) {
	fmt.Printf("%s %s calls %d\n", what, value, calls)
	calls = 0
}

func main() {
	n := rt.NatOf
	report("twice", cb.Twice(f, n(5)).String())
	report("combine", cb.Combine(g, n(2), n(3)).String())
	report("pick", cb.Pick(even, n(4), n(7)).String()+cb.Pick(even, n(5), n(7)).String())
	report("label", cb.Label(name, n(12)))
	report("sumMapped", cb.SumMapped(f, []rt.Nat{n(1), n(2), n(3), n(4)}).String())
	report("iterate", cb.Iterate(f, n(4), n(1)).String())
	report("shift", cb.Shift(neg, "v=", rt.IntOf(10)))
	report("shift negative", cb.Shift(neg, "v=", rt.IntOf(30)))
}
