// Int and fixed-width integers (Fixtures/Numbers.lean; port of
// tests/ts/numbers.test.ts). The edge cases computed by Lean are in
// semantics_test.go.
package tests

import (
	"testing"

	"leanto.gen/fixtures/numbers"
	"leanto.gen/rt"
)

func TestIntDivAndModAreEuclideanAndZeroSafe(t *testing.T) {
	eq(t, numbers.DivMod(z(7), z(2)), pair(z(3), z(1)))
	eq(t, numbers.DivMod(z(-7), z(2)), pair(z(-4), z(1)))
	eq(t, numbers.DivMod(z(7), z(-2)), pair(z(-3), z(1)))
	eq(t, numbers.DivMod(z(-7), z(-2)), pair(z(4), z(1)))
	eq(t, numbers.DivMod(z(-6), z(3)), pair(z(-2), z(0)))
	eq(t, numbers.DivMod(z(5), z(0)), pair(z(0), z(5)))
	eq(t, numbers.DivMod(z(-5), z(0)), pair(z(0), z(-5)))
}

func TestIntArithmeticAndConversions(t *testing.T) {
	eq(t, numbers.IntOps(z(3), z(4)), z(-3+8-(3-4)))
	eq(t, numbers.ClampToNat(z(-3)), n(0))
	eq(t, numbers.ClampToNat(z(3)), n(3))
	eq(t, numbers.AbsDiff(n(3), n(10)), n(7))
	eq(t, numbers.IsNeg(z(-1)), true)
	eq(t, numbers.IsNeg(z(0)), false)
	eq(t, []rt.Int{numbers.Sign(z(-5)), numbers.Sign(z(0)), numbers.Sign(z(9))}, []rt.Int{z(-1), z(0), z(1)})
}

func TestUIntNWrapsModulo2ToTheN(t *testing.T) {
	eq(t, numbers.Wrap64(1<<63, 2), 1)
	eq(t, numbers.Wrap64(1<<64-1, 1), 0)
	eq(t, numbers.Wrap8(3, 5), 254)
	eq(t, numbers.Mix(0xFFFFFFFF), uint32((0xFFFFFFFF<<5)%(1<<32))^((0xFFFFFFFF>>3)&0xFFFF))
	eq(t, numbers.U8ToNat(255), n(256))
	eq(t, numbers.NatToU16(n(70000)), 70000%65536)
	eq(t, numbers.Udiv(7, 0), pair[uint32, uint32](0, 7))
}
