// Big Nat and Int arithmetic on rt directly (not through generated code),
// replaying the Lean-computed cases of tests/vectors/semantics.json
// (natArith, natCmp, natShifts, natBits, natPow, intArith, intCmp,
// intUnary), whose operands cross 2^63, 2^64 and beyond. Besides each
// result, it checks the representation's promises (audit/go G15): one
// representation per value (a computed result is == to the same value
// parsed, converted from a big.Int, or round-tripped through Big), usable
// as a map key, Big returning a copy the caller may modify, NatFromBig and
// IntFromBig not retaining their argument, and Low64/Uint64/Int64 agreeing
// with math/big.
package tests

import (
	"math/big"
	"testing"

	"leanto.gen/rt"
)

type bigCase struct {
	Fn     string `json:"fn"`
	Args   []any  `json:"args"`
	Result any    `json:"result"`
}

// bigNatOK checks that got is the Nat whose decimal is want, in every form.
func bigNatOK(t *testing.T, what string, got rt.Nat, want string) {
	t.Helper()
	if got.String() != want {
		t.Fatalf("%s = %s, Lean says %s", what, got, want)
	}
	b, _ := new(big.Int).SetString(want, 10)
	if got != rt.NatFromString(want) || got != rt.NatFromBig(b) || got != rt.NatFromBig(got.Big()) {
		t.Fatalf("%s: %s has more than one representation", what, want)
	}
	if got.Big().Cmp(b) != 0 {
		t.Fatalf("%s: Big() = %s, want %s", what, got.Big(), want)
	}
	mask := new(big.Int).SetUint64(^uint64(0))
	if got.Low64() != new(big.Int).And(b, mask).Uint64() {
		t.Fatalf("%s: Low64 of %s", what, want)
	}
	if v, ok := got.Uint64(); ok != b.IsUint64() || ok && v != b.Uint64() {
		t.Fatalf("%s: Uint64 of %s", what, want)
	}
	if got.ToInt().String() != want {
		t.Fatalf("%s: ToInt of %s", what, want)
	}
}

// bigIntOK checks that got is the Int whose decimal is want, in every form.
func bigIntOK(t *testing.T, what string, got rt.Int, want string) {
	t.Helper()
	if got.String() != want {
		t.Fatalf("%s = %s, Lean says %s", what, got, want)
	}
	b, _ := new(big.Int).SetString(want, 10)
	if got != rt.IntFromString(want) || got != rt.IntFromBig(b) || got != rt.IntFromBig(got.Big()) {
		t.Fatalf("%s: %s has more than one representation", what, want)
	}
	if got.Big().Cmp(b) != 0 {
		t.Fatalf("%s: Big() = %s, want %s", what, got.Big(), want)
	}
	if v, ok := got.Int64(); ok != b.IsInt64() || ok && v != b.Int64() {
		t.Fatalf("%s: Int64 of %s", what, want)
	}
}

func TestBigNatIntVectors(t *testing.T) {
	var cases []bigCase
	readVectors(t, "semantics.json", &cases)
	str := func(v any) string { return v.(string) }
	res := func(c bigCase, i int) string { return str(c.Result.([]any)[i]) }
	natKeys := map[rt.Nat]string{}
	intKeys := map[rt.Int]string{}
	ran := 0
	for _, c := range cases {
		switch c.Fn {
		case "natArith", "natCmp", "natShifts", "natBits", "natPow":
		case "intArith", "intCmp", "intUnary":
		default:
			continue
		}
		ran++
		if c.Fn[:3] == "nat" {
			a, b := natOf(str(c.Args[0])), natOf(str(c.Args[1]))
			natKeys[a] = str(c.Args[0])
			at := c.Fn + "(" + str(c.Args[0]) + ", " + str(c.Args[1]) + ")"
			switch c.Fn {
			case "natArith":
				for i, r := range []rt.Nat{a.Add(b), a.Sub(b), a.Mul(b), a.Div(b), a.Mod(b)} {
					bigNatOK(t, at, r, res(c, i))
					natKeys[r] = res(c, i)
				}
			case "natCmp":
				r := c.Result.([]any)
				if a.Lt(b) != r[0].(bool) || a.Le(b) != r[1].(bool) || (a == b) != (a.Cmp(b) == 0) {
					t.Fatalf("%s: comparison", at)
				}
				bigNatOK(t, at, a.Max(b), res(c, 2))
				bigNatOK(t, at, a.Min(b), res(c, 3))
			case "natShifts":
				bigNatOK(t, at, a.Shr(b), res(c, 0))
				bigNatOK(t, at, a.Shl(b), res(c, 1))
			case "natBits":
				bigNatOK(t, at, a.And(b), res(c, 0))
				bigNatOK(t, at, a.Or(b), res(c, 1))
				bigNatOK(t, at, a.Xor(b), res(c, 2))
			case "natPow":
				bigNatOK(t, at, a.Pow(b), res(c, 0))
				bigNatOK(t, at, rt.NatOf(2).Pow(b).Mul(a.Pow(rt.NatOf(2))).Add(rt.NatOf(1)), res(c, 1))
			}
			continue
		}
		a := rt.IntFromString(str(c.Args[0]))
		intKeys[a] = str(c.Args[0])
		if c.Fn == "intUnary" {
			at := "intUnary(" + str(c.Args[0]) + ")"
			bigIntOK(t, at, a.Neg(), res(c, 0))
			bigNatOK(t, at, a.ToNat(), res(c, 1))
			bigNatOK(t, at, a.NatAbs(), res(c, 2))
			continue
		}
		b := rt.IntFromString(str(c.Args[1]))
		at := c.Fn + "(" + str(c.Args[0]) + ", " + str(c.Args[1]) + ")"
		if c.Fn == "intCmp" {
			r := c.Result.([]any)
			if a.Lt(b) != r[0].(bool) || a.Le(b) != r[1].(bool) || (a == b) != (a.Cmp(b) == 0) {
				t.Fatalf("%s: comparison", at)
			}
			continue
		}
		for i, r := range []rt.Int{a.Add(b), a.Sub(b), a.Mul(b), a.Div(b), a.Mod(b)} {
			bigIntOK(t, at, r, res(c, i))
			intKeys[r] = res(c, i)
		}
	}
	if ran == 0 {
		t.Fatal("no Nat/Int cases in semantics.json")
	}
	// one key per value: every key still prints as the value it was stored under
	for k, s := range natKeys {
		if k.String() != s {
			t.Fatalf("map key %s holds %s", k, s)
		}
	}
	for k, s := range intKeys {
		if k.String() != s {
			t.Fatalf("map key %s holds %s", k, s)
		}
	}
}

// Big returns the caller's own big.Int; NatFromBig and IntFromBig copy.
func TestBigNatIntNoSharing(t *testing.T) {
	var cases []bigCase
	readVectors(t, "semantics.json", &cases)
	for _, c := range cases {
		if c.Fn != "intUnary" {
			continue
		}
		s := c.Args[0].(string)
		a := rt.IntFromString(s)
		b := a.Big()
		b.Add(b, b)
		if a.String() != s {
			t.Fatalf("writing Big() of %s changed it to %s", s, a)
		}
		src, _ := new(big.Int).SetString(s, 10)
		ai := rt.IntFromBig(src)
		src.Add(src, src)
		if ai.String() != s {
			t.Fatalf("IntFromBig(%s) retained its argument", s)
		}
		if a.Ge(rt.IntOf(0)) {
			n := natOf(s)
			nb := n.Big()
			nb.Add(nb, nb)
			src.SetString(s, 10)
			nf := rt.NatFromBig(src)
			src.Add(src, src)
			if n.String() != s || nf.String() != s {
				t.Fatalf("Nat %s shares a big.Int", s)
			}
		}
	}
}
