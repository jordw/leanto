package main

import (
	"fmt"
	"strings"

	"leanto.gen/rt"
	h "leanto.gen/tests/fixtures/small/fixtures/hosttwins"
)

type step = h.Step[[]string, rt.Nat, []rt.Nat]

func nat(xs ...uint64) []rt.Nat {
	out := []rt.Nat{}
	for _, x := range xs {
		out = append(out, rt.NatOf(x))
	}
	return out
}

func ns(xs []rt.Nat) string {
	parts := []string{}
	for _, x := range xs {
		parts = append(parts, x.String())
	}
	return strings.Join(parts, ",")
}

func renderTrail(t h.Trail[rt.Nat]) string {
	best := "-"
	if t.Best != nil {
		best = t.Best.String()
	}
	return fmt.Sprintf("%s|%s|%s", t.Label, ns(t.Seen), best)
}

func renderRows(t h.Trail[[]rt.Nat]) string {
	rows := []string{}
	for _, r := range t.Seen {
		rows = append(rows, ns(r))
	}
	return fmt.Sprintf("%s|%s", t.Label, strings.Join(rows, ";"))
}

func renderStep(s step) string {
	if a, ok := s.(h.StepAwait[[]string, rt.Nat, []rt.Nat]); ok {
		return fmt.Sprintf("await [%s] %s", strings.Join(a.State, ","), a.Request.String())
	}
	return fmt.Sprintf("done [%s]", ns(s.(h.StepDone[[]string, rt.Nat, []rt.Nat]).Result))
}

func main() {
	t := h.Extend(h.StartTrail("x", nat(1, 2, 3)), rt.NatOf(10))
	fmt.Println(h.TrailSum(t))
	fmt.Println(renderTrail(t))
	fmt.Println(h.TrailSum(h.Trail[rt.Nat]{Label: "h", Seen: nat(7, 8), Best: nil}))
	fmt.Println(h.TrailRows(h.RowsOf(nat(4, 5))))
	fmt.Println(renderRows(h.RowsOf(nat(4, 5))))
	fmt.Println(h.TrailRows(h.Trail[[]rt.Nat]{Label: "ab", Seen: [][]rt.Nat{nat(1), nat(2, 3)}, Best: nil}))
	b := h.Begin([]string{"p", "q"})
	fmt.Println(renderStep(b))
	fmt.Println(renderStep(h.Advance(b, rt.NatOf(9))))
	fmt.Println(ns(h.Finish(h.Advance(b, rt.NatOf(9)))))
	fmt.Println(renderStep(h.Advance(h.StepDone[[]string, rt.Nat, []rt.Nat]{Result: nat(5)}, rt.NatOf(3))))
	fmt.Println(renderStep(h.Begin([]string{})))
	fmt.Println(ns(h.Finish(h.StepDone[[]string, rt.Nat, []rt.Nat]{Result: nat(1, 2)})))
	fmt.Println(h.EncodeTrailOfNat(t))
	fmt.Println(h.EncodeStep(h.Advance(b, rt.NatOf(9))))
	fmt.Println(h.EncodeTrailOfListNat(h.RowsOf(nat(4, 5))))
}
