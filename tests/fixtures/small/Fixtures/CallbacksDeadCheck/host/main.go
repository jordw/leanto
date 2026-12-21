package main

import (
	"fmt"
	"strings"

	"leanto.gen/rt"
	cb "leanto.gen/tests/fixtures/small/fixtures/callbacksdead"
)

var log []string

func f(x rt.Nat) rt.Nat { log = append(log, "f "+x.String()); return x.Mul(rt.NatOf(3)).Add(rt.NatOf(1)) }
func h(a, b rt.Nat) rt.Nat {
	log = append(log, "h "+a.String()+" "+b.String())
	return a.Mul(rt.NatOf(10)).Add(b)
}
func p(x rt.Nat) bool { log = append(log, "p "+x.String()); return x.Mod(rt.NatOf(2)).IsZero() }

func report(what, value string) {
	fmt.Printf("%s %s | %s\n", what, value, strings.Join(log, "; "))
	log = nil
}

func main() {
	n := rt.NatOf
	report("unusedLet small", cb.UnusedLet(f, n(4)).String())
	report("unusedLet large", cb.UnusedLet(f, n(8)).String())
	report("oneBranch even", cb.OneBranch(p, f, n(2)).String())
	report("oneBranch odd", cb.OneBranch(p, f, n(3)).String())
}
