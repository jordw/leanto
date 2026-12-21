package main

import (
	"fmt"

	"leanto.gen/rt"
	ho "leanto.gen/tests/fixtures/small/fixtures/higherorder"
)

func main() {
	for _, x := range []uint64{0, 3, 7} {
		fmt.Printf("withDef=%v\n", ho.WithDef(rt.NatOf(x)))
		fmt.Printf("withLambda=%v\n", ho.WithLambda(rt.NatOf(x)))
		fmt.Printf("withTwo=%v\n", ho.WithTwo(rt.NatOf(x)))
		fmt.Printf("nested=%v\n", ho.Nested(rt.NatOf(x)))
	}
	for _, p := range [][2]uint64{{2, 5}, {0, 4}} {
		fmt.Printf("withPartial=%v\n", ho.WithPartial(rt.NatOf(p[0]), rt.NatOf(p[1])))
	}
	for _, p := range [][3]uint64{{2, 9, 5}, {9, 2, 5}, {1, 8, 0}} {
		fmt.Printf("withChosen=%v\n", ho.WithChosen(rt.NatOf(p[0]), rt.NatOf(p[1]), rt.NatOf(p[2])))
	}
	for _, p := range [][3]uint64{{0, 5, 2}, {3, 5, 2}} {
		fmt.Printf("iterated=%v\n", ho.Iterated(rt.NatOf(p[0]), rt.NatOf(p[1]), rt.NatOf(p[2])))
	}
	for _, p := range [][2]uint64{{3, 5}, {1, 0}} {
		fmt.Printf("iteratedDef=%v\n", ho.IteratedDef(rt.NatOf(p[0]), rt.NatOf(p[1])))
	}
}
