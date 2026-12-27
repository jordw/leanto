package main

import (
	"fmt"

	"leanto.gen/rt"
	cb "leanto.gen/tests/fixtures/small/fixtures/callbacksdecide"
)

// the functions of Answers.lean, each counting its calls; the same lines
var calls = 0

func score(x rt.Nat) rt.Nat { calls++; return x.Mul(rt.NatOf(3)).Add(rt.NatOf(1)) }
func name(n rt.Nat) string  { calls++; return "n" + n.String() }

func report(what string, value any) {
	fmt.Printf("%s %v calls %d\n", what, value, calls)
	calls = 0
}

func main() {
	n := rt.NatOf
	report("atLeast", cb.AtLeast(score, n(10), n(3)))
	report("atLeast not", cb.AtLeast(score, n(11), n(3)))
	report("within", cb.Within(score, n(4), n(9), n(1), n(3)))
	report("within not", cb.Within(score, n(5), n(9), n(1), n(3)))
	report("same", cb.Same(name, n(12), "n12"))
	report("same not", cb.Same(name, n(12), "n1"))
	report("count", cb.Count(score, n(5), []rt.Nat{n(1), n(2), n(3), n(4)}).String())
}
