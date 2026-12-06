// Std.HashMap and Array library functions (Fixtures/Collections.lean): the
// maps and slices as host code sees them. Their results are checked in every
// language by Fixtures/Replay/Collections.lean (replay_test.go).
package tests

import (
	"testing"

	"leanto.gen/fixtures/collections"
	"leanto.gen/rt"
)

func TestHostLookupsCompareKeysByValueAndUpdatesNeverModifyTheirArgument(t *testing.T) {
	eq(t, collections.Tally([]string{"x"}).Get("x"), rt.Some(n(1)))
	// Nat keys compare by value, also beyond 64 bits
	eq(t, collections.OfPairs([]rt.Pair[rt.Nat, rt.Nat]{pair(n(5), n(1))}).Get(rt.NatFromString("5")), rt.Some(n(1)))
	big := rt.NatFromString("100000000000000000000000")
	m := collections.OfPairs([]rt.Pair[rt.Nat, rt.Nat]{pair(big, n(1))})
	eq(t, m.Get(rt.NatFromString("100000000000000000000000")), rt.Some(n(1)))
	m = collections.OfPairs([]rt.Pair[rt.Nat, rt.Nat]{pair(n(1), n(1)), pair(n(2), n(2)), pair(n(3), n(3))})
	_ = collections.Edit(m)
	eq(t, m.Size(), n(3))
	eq(t, m.Get(n(1)), rt.Some(n(1)))
	// nil is the empty list
	eq(t, collections.Edit(collections.OfPairs(nil)), collections.Edit(collections.OfPairs([]rt.Pair[rt.Nat, rt.Nat]{})))
	eq(t, collections.LastOf(nil), collections.LastOf([]rt.Nat{}))
}

func TestImmutableSlicesAreNeverWrittenThrough(t *testing.T) {
	// a slice with spare capacity: pushing onto it must not write into it
	base := make([]rt.Nat, 2, 10)
	a := rt.Push(base, n(1))
	b := rt.Push(base, n(2))
	eq(t, a, nats(0, 0, 1))
	eq(t, b, nats(0, 0, 2))
	xs := nats(1, 2, 3)
	_ = collections.Bump(xs, n(0))
	eq(t, xs, nats(1, 2, 3))
}
