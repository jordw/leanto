package main

import (
	"fmt"

	"leanto.gen/rt"
	n "leanto.gen/tests/fixtures/small/fixtures/nestedtypes"
)

func mk(text string, score uint64, replies ...n.Comment) n.Comment {
	return n.Comment{Text: text, Score: rt.NatOf(score), Replies: replies}
}

func node[A any](value A, kids ...n.Rose[A]) n.Rose[A] { return n.Rose[A]{Value: value, Kids: kids} }

func nats(ks ...uint64) []rt.Nat {
	var out []rt.Nat
	for _, k := range ks {
		out = append(out, rt.NatOf(k))
	}
	return out
}

func main() {
	comment := mk("a", 3, mk("b", 1, mk("c", 5)), mk("d", 4))
	list := n.JsonArr{Xs: []n.Json{n.JsonNum{N: rt.IntOf(-1)}, n.JsonNull{}, n.JsonBool{B: true}}}
	json := n.JsonObj{Fields: []rt.Pair[string, n.Json]{{A: "a", B: list}, {A: "b", B: n.JsonStr{S: "x"}}, {A: "c", B: n.JsonObj{}}}}
	for _, c := range []n.Comment{comment, n.Above(rt.NatOf(2), comment), n.Reply(comment, "new")} {
		fmt.Println(n.Count(c), n.Total(c))
	}
	bin := n.Sub(n.Sub(n.Folder{Files: []string{"x"}}, "usr"), "bin")
	fmt.Println(n.Path(bin), n.ParentName(bin), len(bin.Files))
	for _, k := range []string{"a", "b", "zz"} {
		if j := n.Get(json, k); j == nil {
			fmt.Println("none")
		} else {
			fmt.Println(n.Nodes(*j))
		}
	}
	fmt.Println(n.Nodes(json))
	inner := n.ExprBlock{S: n.StmtAdd{E: n.ExprLit{N: rt.NatOf(3)}, Rest: n.StmtDone{}}}
	fmt.Println(n.Run(n.Wrap(rt.NatOf(5))), n.Run(n.ExprBlock{S: n.StmtAdd{E: n.ExprLit{N: rt.NatOf(2)}, Rest: n.StmtAdd{E: inner, Rest: n.StmtDone{}}}}))
	rose := node(rt.NatOf(1), node(rt.NatOf(2), node(rt.NatOf(3))), node(rt.NatOf(4)))
	fmt.Println(n.Sum(rose), n.First(node("x", node("y"), node("z"))), n.First(node("x")))
	fmt.Println(n.Same(n.IndexOf(nats(3, 1, 2, 1)), n.IndexOf(nats(3, 1, 1, 2))), n.Same(n.IndexOf(nats(3, 1)), n.IndexOf(nats(1, 3))))
	deep := comment
	for range 200 {
		deep = mk("up", 0, deep)
	}
	fmt.Println(n.Count(deep))
}
