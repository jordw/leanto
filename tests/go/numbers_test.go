// Int and fixed-width integers (Examples/Numbers.lean; port of
// tests/ts/numbers.test.ts), and the edge cases of tests/vectors/numberedges.json,
// computed by Lean, run through the generated functions and the runtime.
package tests

import (
	"fmt"
	"testing"

	"leanto.gen/examples/numbers"
	"leanto.gen/examples/spike"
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

type edges struct {
	Nat   []map[string]any `json:"nat"`
	Shift []map[string]any `json:"shift"`
	Int   []map[string]any `json:"int"`
	Uint  map[string][][]string
	Str   [][]string `json:"strLength"`
}

func intOf(s string) rt.Int { return rt.IntFromString(s) }

func TestNatEdgeCasesMatchLean(t *testing.T) {
	var v edges
	readVectors(t, "numberedges.json", &v)
	if len(v.Nat) != 196 {
		t.Fatalf("%d nat rows", len(v.Nat))
	}
	for _, r := range v.Nat {
		a, b := natOf(r["a"].(string)), natOf(r["b"].(string))
		got := map[string]any{
			"a": a.String(), "b": b.String(), "add": a.Add(b).String(), "sub": a.Sub(b).String(),
			"mul": a.Mul(b).String(), "div": a.Div(b).String(), "mod": a.Mod(b).String(),
			"lt": a.Lt(b), "le": a.Le(b), "max": a.Max(b).String(), "min": a.Min(b).String(),
		}
		sameJSON(t, got, r, fmt.Sprintf("%v, %v", a, b))
		if (a == b) != (a.Cmp(b) == 0) {
			t.Errorf("%v == %v disagrees with Cmp", a, b)
		}
	}
	for _, r := range v.Shift {
		a, k := natOf(r["a"].(string)), natOf(r["k"].(string))
		got := map[string]any{"a": a.String(), "k": k.String(), "shl": a.Shl(k).String(), "shr": a.Shr(k).String()}
		sameJSON(t, got, r, fmt.Sprintf("%v, %v", a, k))
	}
}

func TestIntEdgeCasesMatchLean(t *testing.T) {
	var v edges
	readVectors(t, "numberedges.json", &v)
	if len(v.Int) != 289 {
		t.Fatalf("%d int rows", len(v.Int))
	}
	for _, r := range v.Int {
		a, b := intOf(r["a"].(string)), intOf(r["b"].(string))
		dm := numbers.DivMod(a, b)
		got := map[string]any{
			"a": a.String(), "b": b.String(), "add": a.Add(b).String(), "sub": a.Sub(b).String(),
			"mul": a.Mul(b).String(), "div": a.Div(b).String(), "mod": a.Mod(b).String(),
			"lt": a.Lt(b), "le": a.Le(b), "neg": a.Neg().String(), "toNat": a.ToNat().String(),
			"natAbs": a.NatAbs().String(), "divMod": []string{dm.Fst.String(), dm.Snd.String()},
			"intOps": numbers.IntOps(a, b).String(), "sign": numbers.Sign(a).String(),
		}
		sameJSON(t, got, r, fmt.Sprintf("%v, %v", a, b))
	}
}

func TestUIntEdgeCasesMatchLean(t *testing.T) {
	var v edges
	readVectors(t, "numberedges.json", &v)
	u := func(s string) uint64 { return u64Of(s) }
	for _, r := range v.Uint["wrap64"] {
		eq(t, fmt.Sprint(numbers.Wrap64(u(r[0]), u(r[1]))), r[2], "wrap64 ", r)
	}
	for _, r := range v.Uint["wrap8"] {
		eq(t, fmt.Sprint(numbers.Wrap8(uint8(u(r[0])), uint8(u(r[1])))), r[2], "wrap8 ", r)
	}
	for _, r := range v.Uint["mix"] {
		eq(t, fmt.Sprint(numbers.Mix(uint32(u(r[0])))), r[1], "mix ", r)
	}
	for _, r := range v.Uint["udiv"] {
		d := numbers.Udiv(uint32(u(r[0])), uint32(u(r[1])))
		eq(t, []string{fmt.Sprint(d.Fst), fmt.Sprint(d.Snd)}, r[2:], "udiv ", r)
	}
	for _, r := range v.Uint["u8ToNat"] {
		eq(t, numbers.U8ToNat(uint8(u(r[0]))).String(), r[1], "u8ToNat ", r)
	}
	for _, r := range v.Uint["natToU16"] {
		eq(t, fmt.Sprint(numbers.NatToU16(natOf(r[0]))), r[1], "natToU16 ", r)
	}
	if len(v.Uint["wrap64"]) != 64 || len(v.Uint["natToU16"]) != 14 {
		t.Fatal("missing uint rows")
	}
}

func TestStringLengthEdgeCasesMatchLean(t *testing.T) {
	var v edges
	readVectors(t, "numberedges.json", &v)
	for _, r := range v.Str {
		eq(t, spike.StdOps(r[0], n(3), nil, nil).Fst.String(), r[1], r[0])
	}
	if len(v.Str) != 7 {
		t.Fatal("missing string rows")
	}
}
