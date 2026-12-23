package main

import (
	"fmt"

	"leanto.gen/rt"
	gapi "leanto.gen/tests/fixtures/small/fixtures/models/g/api"
	hapi "leanto.gen/tests/fixtures/small/fixtures/models/h/api"
	iapi "leanto.gen/tests/fixtures/small/fixtures/models/i/api"
)

func main() {
	big := rt.NatOf(1 << 35)
	for _, n := range []rt.Nat{rt.NatOf(0), rt.NatOf(7), big.Mul(big)} {
		fmt.Println(gapi.TwiceScore(n))
		fmt.Println(hapi.BumpedScore(n))
		fmt.Println(iapi.Inside(n))
	}
}
