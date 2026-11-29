// Regressions found by the VERINA corpus (Fixtures/Regress.lean,
// corpus/REPORT.md; port of tests/ts/regress.test.ts). Expected values are
// Lean's own (`#eval`).
package tests

import (
	"testing"

	"leanto.gen/fixtures/regress"
	"leanto.gen/fixtures/regress/child"
	"leanto.gen/rt"
)

func zs(vs ...int64) []rt.Int {
	out := make([]rt.Int, len(vs))
	for i, v := range vs {
		out[i] = rt.IntOf(v)
	}
	return out
}

func pt(x uint64, y int64) regress.Pt { return regress.Pt{X: n(x), Y: z(y)} }

func TestDecidableIsABool(t *testing.T) {
	eq(t, []bool{regress.IsOdd(z(3)), regress.IsOdd(z(-3)), regress.IsOdd(z(4)), regress.IsOdd(z(0))},
		[]bool{true, true, false, false})
	eq(t, []bool{regress.NotBelow(n(1), n(2)), regress.NotBelow(n(2), n(2)), regress.NotBelow(n(3), n(2))},
		[]bool{false, true, true})
	eq(t, []bool{regress.Differ("a", "b"), regress.Differ("a", "a")}, []bool{true, false})
	var pow []bool
	for _, v := range zs(16, 8, 6, 1, 0, -4) {
		pow = append(pow, regress.IsPow2(v))
	}
	eq(t, pow, []bool{true, true, false, true, false, false})
	eq(t, regress.FirstOdd(zs(2, 4, -3, 5)), rt.Some(n(2)))
	eq(t, regress.FirstOdd(zs(2, 4)), rt.None[rt.Nat]())
	eq(t, regress.FirstOdd(nil), rt.None[rt.Nat]())
}

func TestEqOnLists(t *testing.T) {
	eq(t, []bool{regress.SameList(zs(1, 2), zs(1, 2)), regress.SameList(zs(1, 2), zs(1, 3)),
		regress.SameList(nil, nil), regress.SameList(zs(1), nil), regress.SameList(zs(1, 2), zs(1))},
		[]bool{true, false, true, false, false})
	eq(t, []bool{regress.SamePts([]regress.Pt{pt(1, -1), pt(2, 2)}, []regress.Pt{pt(1, -1), pt(2, 2)}),
		regress.SamePts([]regress.Pt{pt(1, -1)}, []regress.Pt{pt(1, 1)}),
		regress.SamePts(nil, []regress.Pt{pt(0, 0)})},
		[]bool{true, false, false})
	eq(t, []bool{regress.SameNested([][]rt.Nat{nats(1), nats(2, 3)}, [][]rt.Nat{nats(1), nats(2, 3)}),
		regress.SameNested([][]rt.Nat{nats(1), nats(2, 3)}, [][]rt.Nat{nats(1), nats(2)}),
		regress.SameNested([][]rt.Nat{nil}, [][]rt.Nat{nil})},
		[]bool{true, false, true})
	main := zs(3, 1, 2, 4)
	eq(t, []bool{regress.IsSublist(zs(1, 2), main), regress.IsSublist(zs(2, 3), main),
		regress.IsSublist(zs(3, 1), main), regress.IsSublist(zs(4), main), regress.IsSublist(zs(5), main),
		regress.IsSublist(nil, nil), regress.IsSublist(zs(1, 2, 3), zs(1, 2))},
		[]bool{true, false, true, true, false, true, false})
}

func TestNamesThatDifferOnlyInCase(t *testing.T) {
	// `CountBelow` (exported) and `countBelow` are one Go name: the helper is numbered
	eq(t, regress.CountBelow(zs(1, 2, 3, 4, 5), z(3)), n(2))
	eq(t, regress.CountBelow(nil, z(10)), n(0))
	eq(t, regress.CountBelow2(zs(-1, 0, 1), z(0)), n(1))
	var roots []rt.Nat
	for _, v := range nats(16, 26, 0, 1, 15, 99) {
		roots = append(roots, regress.SquareRoot(v))
	}
	eq(t, roots, nats(4, 5, 0, 1, 3, 9))
	eq(t, regress.CaseParams(n(1), n(2)), n(12))
}

func TestGetBangOnArraysOfArrays(t *testing.T) {
	a := [][]rt.Nat{nats(1, 2), nats(3, 4)}
	eq(t, regress.SetCell(a, n(1), n(0), n(9)), [][]rt.Nat{nats(1, 2), nats(9, 4)})
	eq(t, regress.SetCell(a, n(5), n(0), n(9)), a)
	eq(t, a, [][]rt.Nat{nats(1, 2), nats(3, 4)}, "unchanged")
	eq(t, []rt.Nat{regress.Cell(a, n(1), n(1)), regress.Cell(a, n(2), n(0)), regress.Cell(a, n(0), n(7))},
		nats(4, 0, 0))
	r := [][]rt.Int{zs(1, -2), zs(3)}
	eq(t, [][]rt.Int{regress.Row(r, n(0)), regress.Row(r, n(1)), regress.Row(r, n(2))},
		[][]rt.Int{zs(1, -2), zs(3), nil})
}

// Found by a code review; the values are checked by `#guard` in Fixtures/Regress.lean.
func TestReviewFindings(t *testing.T) {
	eq(t, []rt.Int{regress.NegNeg(z(5)), regress.NegNeg(z(-2)), regress.NegNegLit(z(2))}, zs(5, -2, 6))
	eq(t, []rt.Nat{regress.Payload(z(0)), regress.Payload(z(4)), regress.Payload(z(-1)), regress.Payload(z(-5))},
		nats(1, 5, 0, 8))
	eq(t, regress.Narrow2(regress.Wide{A: n(1), B: n(2), C: n(3)}), regress.Narrow{A: n(1), B: n(2)})
	eq(t, regress.BumpA(regress.Wide{A: n(1), B: n(2), C: n(3)}), regress.Wide{A: n(2), B: n(2), C: n(3)})
	eq(t, []string{regress.LabelOf(regress.MkItem("x")), regress.LabelOf(regress.LabeledBlank{})}, []string{"x1", "?"})
	eq(t, []rt.Nat{regress.Foo(n(3)), regress.Foo2(n(3)), regress.FooBoth(n(3)), regress.Doubles(n(1), n(2))},
		nats(4, 6, 406, 12))
}

func TestUtf8BytesAndUIntWidthConversions(t *testing.T) {
	eq(t, []rt.Nat{regress.Utf8Sum("aé€𝄞"), regress.Utf8Size("aé€𝄞"), regress.Utf8Size("")}, nats(1676, 10, 0))
	eq(t, regress.Widths(0xFFFF_FF01), rt.Pair[uint8, uint64]{Fst: 1, Snd: 0x2_FFFF_FD03})
	eq(t, regress.FoldU16([]uint8{200, 255, 1}), uint16(15427))
}

func TestReview20261129(t *testing.T) {
	// keys with a derived BEq; host-order lists as a haystack
	eq(t, []rt.Nat{regress.Swatches(nats(0, 1, 2, 3, 4, 5, 6, 7)), regress.Swatches(nats()),
		regress.DecKeys(nats(0, 1, 2, 3, 4, 5, 6))}, nats(6, 0, 6))
	eq(t, []bool{regress.DoubledHas(nats(1, 2, 3), n(4)), regress.DoubledHas(nats(1, 2, 3), n(3)),
		regress.BigElem(nats(1, 5), n(5)), regress.BigElem(nats(1, 5), n(1))}, []bool{true, false, true, false})
}

func TestModuleUnderAModuleWithItsOwnFile(t *testing.T) {
	eq(t, child.ViaParent(n(3)), "p406")
}
