// Behaviour of the generated Go for Examples/ (port of tests/ts/examples.test.ts).
package tests

import (
	"testing"

	"leanto.gen/examples/billing"
	"leanto.gen/fixtures/spike"
	"leanto.gen/rt"
)

func TestSubtotalSumsUnitPriceTimesQuantity(t *testing.T) {
	items := []billing.LineItem{
		{Sku: "a", UnitCents: n(250), Qty: n(2)},
		{Sku: "b", UnitCents: n(99), Qty: n(3)},
	}
	eq(t, billing.Subtotal(items), n(797))
	eq(t, billing.Subtotal(nil), n(0))
	// no overflow: values beyond 2^64
	big := n(1).Shl(n(60))
	eq(t, billing.Subtotal([]billing.LineItem{{Sku: "x", UnitCents: big, Qty: n(30)}}), big.Mul(n(30)))
	eq(t, billing.Subtotal([]billing.LineItem{{Sku: "x", UnitCents: big, Qty: n(30)}}).String(), "34587645138205409280")
}

func TestTierPctMatchesEachEnumConstructor(t *testing.T) {
	eq(t, []rt.Nat{billing.TierPct(billing.TierBasic), billing.TierPct(billing.TierSilver), billing.TierPct(billing.TierGold)},
		nats(0, 5, 15))
}

func TestNatSubtractionTruncatesAtZero(t *testing.T) {
	eq(t, spike.PosNatPred(spike.PosNat{Val: n(1)}), n(0))
	// stdOps: s.length + (n - 3) + xs.length, a.push n
	eq(t, spike.StdOps("ab", n(1), nats(7), nats(1)), pair(n(3), nats(1, 1)))
}

func TestStringLengthCountsCodePoints(t *testing.T) {
	eq(t, spike.StdOps("👍é", n(3), nil, nil), pair(n(2), nats(3)))
}

func TestTaggedUnions(t *testing.T) {
	eq(t, spike.Area(spike.ShapeCircle{R: n(2)}), n(12))
	eq(t, spike.Area(spike.ShapeRect{W: n(3), H: n(4)}), n(12))
	eq(t, spike.Area(spike.ShapeEmpty{}), n(0))
}

func TestPolymorphicFunctionsAndStructures(t *testing.T) {
	eq(t, spike.FirstOr([]string{}, "d"), "d")
	eq(t, spike.FirstOr([]string{"x", "y"}, "d"), "x")
	eq(t, spike.Swap(spike.Pair[rt.Nat]{Fst: n(1), Snd: n(2)}), spike.Pair[rt.Nat]{Fst: n(2), Snd: n(1)})
	eq(t, spike.SafeHead([]string{"only"}), "only")
}

func TestSelfTailRecursionOverAListRunsAsALoopInLinearTime(t *testing.T) {
	// 10^6 elements: a loop that copied the tail each step would never finish
	xs := make([]rt.Nat, 1_000_000)
	for i := range xs {
		xs[i] = n(uint64(i))
	}
	eq(t, spike.SumAcc(xs, n(0)), n(999_999*1_000_000/2))
	eq(t, spike.DropSmall(nats(1, 2, 30, 4)), nats(30, 4))
	eq(t, spike.DropSmall(nats(1, 2)), nil)
}

func TestALambdaCapturingAParameterSeesTheValueOfItsOwnIteration(t *testing.T) {
	// adders [1, 2] 10 [] = [fun y => y + 2 + 11, fun y => y + 1 + 10]
	fs := spike.Adders(nats(1, 2), n(10), nil)
	eq(t, rt.Map(fs, func(f func(rt.Nat) rt.Nat) rt.Nat { return f(n(0)) }), nats(13, 11))
}

func TestJoinPointsAndUserCalls(t *testing.T) {
	eq(t, spike.Classify(n(11), "!"), "big!")
	eq(t, spike.Classify(n(10), "!"), "small!")
	// z = x + 1 = 3; z*z + z*x + y*z + x*y*z = 9 + 6 + 15 + 30
	eq(t, spike.JoinPt(true, n(2), n(5)), n(60))
	eq(t, spike.Quad(n(3)), n(12))
}
