// Library coverage (Fixtures/Lib.lean; port of tests/ts/lib.test.ts): native
// mappings and library functions translated from their Lean definitions.
package tests

import (
	"testing"

	"leanto.gen/fixtures/lib"
	"leanto.gen/fixtures/spike"
	"leanto.gen/rt"
)

var orders = []lib.Order{
	{ID: "a", Cents: n(100), Paid: true},
	{ID: "b", Cents: n(250), Paid: false},
	{ID: "c", Cents: n(40), Paid: false},
}

func TestFilterFoldAllIsEmpty(t *testing.T) {
	eq(t, lib.UnpaidTotal(orders), n(290))
	eq(t, lib.AllPaid(orders), false)
	eq(t, lib.AllPaid(nil), false)
	eq(t, lib.AllPaid(orders[:1]), true)
}

func TestFindHeadOptionMapGetD(t *testing.T) {
	eq(t, lib.CentsOf(orders, "b"), n(250))
	eq(t, lib.CentsOf(orders, "zz"), n(0))
	eq(t, lib.FirstID(orders), "a")
	eq(t, lib.FirstID(nil), "none")
}

func TestGetLastOptionBindZipWithPartitionToString(t *testing.T) {
	eq(t, lib.LastCents(orders), rt.None[rt.Nat]())
	eq(t, lib.LastCents(orders[:1]), rt.Some(n(100)))
	eq(t, lib.LastCents(nil), rt.None[rt.Nat]())
	eq(t, lib.PairSums(nats(1, 2, 3), nats(10, 20)), nats(11, 22))
	eq(t, lib.Split(orders), pair(orders[:1], orders[1:]))
	eq(t, lib.Label(n(42)), "#42")
}

func TestCursorOffsetsATailOfATail(t *testing.T) {
	eq(t, spike.PairProducts(nats(1, 2, 3, 4, 5), n(0)), n(14))
	eq(t, spike.LastOr(n(9), nil), n(9))
	eq(t, spike.LastOr(n(9), nats(1, 2, 3)), n(3))
	big := make([]rt.Nat, 1_000_000)
	for i := range big {
		big[i] = n(uint64(i))
	}
	eq(t, spike.LastOr(n(0), big), n(999_999))
}

func TestPartialApplicationAndFunctionsReturningFunctions(t *testing.T) {
	eq(t, lib.Doubled(nats(1, 2)), nats(2, 4))
	eq(t, lib.AddOneTo(nats(1, 2)), nats(2, 3))
	eq(t, lib.Three(), n(3))
}
