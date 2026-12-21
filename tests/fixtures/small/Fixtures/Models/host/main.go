package main

import (
	"fmt"

	aapi "leanto.gen/tests/fixtures/small/fixtures/models/a/api"
	bapi "leanto.gen/tests/fixtures/small/fixtures/models/b/api"
	"leanto.gen/rt"
)

func main() {
	// One Decision type, from B's API, passed into A's API.
	d := bapi.Decision{Amount: rt.NatOf(7), Votes: []rt.Nat{rt.NatOf(1), rt.NatOf(2), rt.NatOf(3)}}
	fmt.Println(aapi.Score(d))
	fmt.Println(bapi.Total(d))
	fmt.Println(aapi.Bumped(d).Amount)
}
