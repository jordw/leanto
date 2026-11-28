// Std.HashMap and Array library functions (Examples/Collections.lean; port of
// tests/ts/collections.test.ts). Expected values are Lean's own (`#eval`).
package tests

import (
	"testing"

	"leanto.gen/examples/collections"
	"leanto.gen/rt"
)

func pairs(kvs ...uint64) []rt.Pair[rt.Nat, rt.Nat] {
	var out []rt.Pair[rt.Nat, rt.Nat]
	for i := 0; i < len(kvs); i += 2 {
		out = append(out, pair(n(kvs[i]), n(kvs[i+1])))
	}
	return out
}

func TestHashMapInsertGetDGetOnANativeMap(t *testing.T) {
	eq(t, collections.CountOf([]string{"a", "b", "a", "c", "a"}, "a"), n(3))
	eq(t, collections.CountOf([]string{"a", "b"}, "z"), n(0))
	eq(t, collections.Lookup(collections.OfPairs(pairs(1, 10, 2, 20, 1, 11)), n(1)), rt.Some(n(11)))
	eq(t, collections.Lookup(collections.OfPairs(pairs(1, 10)), n(3)), rt.None[rt.Nat]())
	eq(t, collections.LookupOr(collections.OfPairs(pairs(1, 10)), n(1)), n(10))
	eq(t, collections.LookupOr(collections.OfPairs(pairs(1, 10)), n(2)), n(0))
	eq(t, collections.Tally([]string{"x"}).Get("x"), rt.Some(n(1)))
	// Nat keys compare by value, also beyond 64 bits
	eq(t, collections.OfPairs(pairs(5, 1)).Get(rt.NatFromString("5")), rt.Some(n(1)))
	big := rt.NatFromString("100000000000000000000000")
	m := collections.OfPairs([]rt.Pair[rt.Nat, rt.Nat]{pair(big, n(1))})
	eq(t, m.Get(rt.NatFromString("100000000000000000000000")), rt.Some(n(1)))
}

func TestHashMapEraseInsertIfNewModifyAlterSizeContainsIsEmpty(t *testing.T) {
	m := collections.OfPairs(pairs(1, 1, 2, 2, 3, 3, 4, 4, 5, 5))
	eq(t, collections.Edit(m), pair(n(4), pair(false, n(107))))
	eq(t, collections.Edit(collections.OfPairs(nil)), pair(n(2), pair(false, n(90))))
	// updates never modify their argument
	eq(t, m.Size(), n(5))
	eq(t, m.Get(n(1)), rt.Some(n(1)))
}

func TestArrayFunctionsWithStartStopRanges(t *testing.T) {
	eq(t, collections.SumRange(nats(1, 2, 3, 4, 5), n(1), n(3)), n(5))
	eq(t, collections.SumRange(nats(1, 2, 3, 4, 5), n(2), n(99)), n(12))
	eq(t, collections.SumRange(nats(1, 2, 3), n(3), n(1)), n(0))
	eq(t, collections.SumAll(nats(1, 2, 3)), n(6))
	eq(t, []bool{collections.AllPos(nats(0, 1, 2), n(1), n(3)), collections.AllPos(nats(0, 1, 2), n(0), n(3))},
		[]bool{true, false})
	eq(t, []bool{collections.AnyBig(nats(10, 1, 2), n(1), n(9)), collections.AnyBig(nats(1, 10), n(0), n(1)),
		collections.AnyBig(nats(1, 10), n(0), n(2))}, []bool{false, false, true})
	eq(t, collections.Evens(nats(1, 2, 3, 4, 6), n(1), n(4)), nats(2, 4))
	eq(t, collections.Slice(nats(1, 2, 3, 4), n(1), n(3)), nats(2, 3))
	eq(t, collections.Slice(nats(1, 2, 3), n(2), n(1)), nil)
	eq(t, collections.Slice(nats(1, 2, 3), n(1), n(10)), nats(2, 3))
}

func TestArrayModifyEraseIdxBangBackGetD(t *testing.T) {
	eq(t, collections.Bump(nats(1, 2), n(1)), nats(1, 3))
	eq(t, collections.Bump(nats(1, 2), n(5)), nats(1, 2))
	eq(t, collections.DropAt(nats(1, 2, 3), n(1)), nats(1, 3))
	// out of range Lean panics and returns `default`
	eq(t, collections.DropAt(nats(1, 2, 3), n(7)), nil)
	eq(t, collections.LastOf(nats(1, 2, 3)), rt.Some(n(3)))
	eq(t, collections.LastOf(nil), rt.None[rt.Nat]())
	eq(t, []rt.Nat{collections.GetOr(nats(1), n(0)), collections.GetOr(nats(1), n(4))}, nats(1, 99))
}

func TestListMergeSortStableAndLeansAlgorithmForOrdersThatAreNotTotal(t *testing.T) {
	ks := func(kvs ...any) []rt.Pair[rt.Nat, string] {
		var out []rt.Pair[rt.Nat, string]
		for i := 0; i < len(kvs); i += 2 {
			out = append(out, pair(n(uint64(kvs[i].(int))), kvs[i+1].(string)))
		}
		return out
	}
	eq(t, collections.SortDesc(nats(3, 1, 4, 1, 5, 9, 2, 6)), nats(9, 6, 5, 4, 3, 2, 1, 1))
	eq(t, collections.SortByKey(ks(2, "a", 1, "b", 2, "c", 1, "d")), ks(1, "b", 1, "d", 2, "a", 2, "c"))
	eq(t, collections.SortStrict(ks(2, "a", 1, "b", 2, "c", 1, "d", 2, "e")),
		ks(1, "d", 1, "b", 2, "e", 2, "c", 2, "a"))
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
