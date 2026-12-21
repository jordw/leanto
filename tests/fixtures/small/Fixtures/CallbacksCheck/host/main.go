package main

import (
	"fmt"

	"leanto.gen/rt"
	cb "leanto.gen/tests/fixtures/small/fixtures/callbacks"
)

// the same functions as Answers.lean's: f x = 3 x + 1, g a b = 10 a + b, even, name n = "n" ++ n, neg x = 7 - x
func f(x rt.Nat) rt.Nat { return x.Mul(rt.NatOf(3)).Add(rt.NatOf(1)) }
func g(a, b rt.Nat) rt.Nat { return a.Mul(rt.NatOf(10)).Add(b) }
func even(x rt.Nat) bool { return x.Mod(rt.NatOf(2)).IsZero() }
func name(n rt.Nat) string { return "n" + n.String() }
func neg(x rt.Int) rt.Int { return rt.IntOf(7).Sub(x) }

func main() {
	n := rt.NatOf
	fmt.Printf("twice %v\n", cb.Twice(f, n(5)))
	fmt.Printf("combine %v\n", cb.Combine(g, n(2), n(3)))
	fmt.Printf("pick %v %v\n", cb.Pick(even, n(4), n(7)), cb.Pick(even, n(5), n(7)))
	fmt.Printf("label %v\n", cb.Label(name, n(12)))
	fmt.Printf("sumMapped %v\n", cb.SumMapped(f, []rt.Nat{n(1), n(2), n(3), n(4)}))
	fmt.Printf("iterate %v\n", cb.Iterate(f, n(4), n(1)))
	fmt.Printf("shift %v %v\n", cb.Shift(neg, "v=", rt.IntOf(10)), cb.Shift(neg, "v=", rt.IntOf(3)))
}
