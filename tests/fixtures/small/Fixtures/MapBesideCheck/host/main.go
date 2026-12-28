package main

import (
	"fmt"
	"strings"

	"leanto.gen/rt"
	mb "leanto.gen/tests/fixtures/small/fixtures/mapbeside"
)

func tagged(ns ...uint64) mb.Tagged {
	tags := []rt.Nat{}
	for _, n := range ns {
		tags = append(tags, rt.NatOf(n))
	}
	return mb.Tagged{Tags: tags}
}

func main() {
	m := mb.Count(mb.Count(mb.NoCounts(), "a", tagged(1, 2)), "b", tagged())
	fmt.Println(strings.Join(mb.Entries(m), ","))
	fmt.Println(strings.Join(mb.Entries(mb.Count(m, "a", tagged(3))), ","))
	fmt.Println(mb.PagesIn(mb.Book2([]string{"x", "yy", "x"})))
}
