package main

import (
	"fmt"
	"strings"

	"leanto.gen/rt"
	r "leanto.gen/tests/fixtures/small/fixtures/recursivetypes"
)

func keys(t r.Tree[rt.Nat]) []string {
	n, ok := t.(r.TreeNode[rt.Nat])
	if !ok {
		return nil
	}
	return append(append(keys(n.Left), n.Key.String()), keys(n.Right)...)
}

func main() {
	var rule r.Rule = r.RuleAnd{
		A: r.RuleNot{R: r.RuleNot{R: r.RuleRole{Name: "admin"}}},
		B: r.RuleOr{A: r.RuleAbove{Cents: rt.NatOf(100)}, B: r.RuleNot{R: r.RuleRole{Name: "guest"}}},
	}
	query := r.QueryBoth{A: r.QueryTags{Names: []string{"a", "b"}}, B: r.QueryBoth{A: r.QueryTags{}, B: r.QueryTags{Names: []string{"c"}}}}
	simple := r.Simplify(rule)
	fmt.Println(r.Text(rule))
	fmt.Println(r.Text(simple))
	fmt.Println(r.Depth(rule), r.Depth(simple))
	fmt.Println(r.Same(rule, simple), r.Same(simple, r.Simplify(simple)))
	for _, w := range []r.Who{{Role: "admin", Cents: rt.NatOf(5)}, {Role: "guest", Cents: rt.NatOf(500)}, {Role: "admin", Cents: rt.NatOf(500)}} {
		fmt.Println(r.Allows(w, rule))
	}
	for _, cents := range []uint64{500, 0} {
		found := r.First(r.Who{Role: "guest", Cents: rt.NatOf(cents)}, []r.Named{{Name: "x", Rule: rule}, {Name: "y", Rule: r.RuleAbove{Cents: rt.NatOf(1)}}})
		if found == nil {
			fmt.Println("none")
		} else {
			fmt.Println(r.Text(*found))
		}
	}
	fmt.Println(strings.Join(r.Names(query), ","), strings.Join(r.Names(r.Swap(query)), ","))
	var t r.Tree[rt.Nat] = r.TreeLeaf[rt.Nat]{}
	for _, k := range []uint64{4, 2, 9, 2, 7} {
		t = r.Insert(rt.NatOf(k), t)
	}
	fmt.Println(r.Sum(t), strings.Join(keys(t), ","))
	fmt.Println(r.Last("-", r.PathStep{Name: "a", Rest: r.PathStep{Name: "b", Rest: r.PathDone{}}}))
	fmt.Println(r.Last("-", r.PathDone{}))
	deep := rule
	for range 200 {
		deep = r.RuleAnd{A: deep, B: r.RuleRole{Name: "x"}}
	}
	fmt.Println(r.Depth(deep))
}
