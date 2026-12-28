package main

import (
	"fmt"
	"strings"

	"leanto.gen/rt"
	cb "leanto.gen/tests/fixtures/small/fixtures/callbacksorder"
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
	report("argOrder", cb.ArgOrder(f, h, n(1), n(2)).String())
	report("sumOrder", cb.SumOrder(f, n(1), n(2)).String())
	report("andOrder 0 1", fmt.Sprint(cb.AndOrder(p, n(0), n(1))))
	report("andOrder 1 0", fmt.Sprint(cb.AndOrder(p, n(1), n(0))))
	report("orOrder 0 1", fmt.Sprint(cb.OrOrder(p, n(0), n(1))))
	report("orOrder 1 0", fmt.Sprint(cb.OrOrder(p, n(1), n(0))))
	report("ifOrder 2", cb.IfOrder(p, f, n(2)).String())
	report("ifOrder 3", cb.IfOrder(p, f, n(3)).String())
	report("condOrder 2 4", cb.CondOrder(p, f, n(2), n(4)).String())
	report("condOrder 2 3", cb.CondOrder(p, f, n(2), n(3)).String())
	report("condOrder 1 4", cb.CondOrder(p, f, n(1), n(4)).String())
	report("matchOrder succ", cb.MatchOrder(f, n(5)).String())
	report("matchOrder zero", cb.MatchOrder(f, n(0)).String())
	report("letOrder", cb.LetOrder(f, n(1), n(2)).String())
	report("nested", cb.Nested(f, h, n(1), n(2)).String())
	report("mapSum", cb.MapSum(f, []rt.Nat{n(1), n(2), n(3)}).String())
	report("foldrOrder", cb.FoldrOrder(h, []rt.Nat{n(1), n(2), n(3)}).String())
	report("foldTwice", cb.FoldTwice(h, []rt.Nat{n(1), n(2), n(3)}).String())
	report("foldFirsts", cb.FoldFirsts(f, []rt.Nat{n(1), n(2), n(3)}).String())
	report("filterCount", cb.FilterCount(p, []rt.Nat{n(1), n(2), n(3), n(4)}).String())
	report("recList", cb.RecList(f, []rt.Nat{n(1), n(2), n(3)}).String())
	report("spec", cb.Spec(f, n(1)).String())
	report("viaBranch even", cb.ViaBranch(p, f, n(2)).String())
	report("viaBranch odd", cb.ViaBranch(p, f, n(3)).String())
}
