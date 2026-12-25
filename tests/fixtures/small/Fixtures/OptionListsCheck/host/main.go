package main

import (
	"fmt"

	"leanto.gen/rt"
	o "leanto.gen/tests/fixtures/small/fixtures/optionlists"
)

func main() {
	two, three := o.Leaf(rt.NatOf(2)), o.Leaf(rt.NatOf(3))
	t := o.Gather([]*o.T{&two, nil, &three})
	for _, x := range []o.T{t, o.Wrap(t), o.Wrap(o.Wrap(o.Leaf(rt.NatOf(7))))} {
		fmt.Println(o.Shown(x))
	}
}
