// Edge cases of Lean semantics (Examples/Edge.lean; port of
// tests/java/edge/EdgeTest.java), replayed against Lean's own results
// (tests/vectors/edge.json, from tests/vectors/Edge.lean): UInt64 above 2^63,
// shifts modulo the width, Nat/Int division and modulo by zero, Euclidean Int
// division, String.length in code points, an enum switch into a join point,
// simultaneous assignment, and closures built in loops. Examples.Edge is
// generated as its own module, leanto.edge (edge/gen).
package tests

import (
	"fmt"
	"reflect"
	"strings"
	"testing"

	"leanto.edge/examples/edge"
	"leanto.edge/rt"
)

// edgeJSON is a result as the vectors encode it: numbers as decimal strings,
// a right-nested Pair as a flat array.
func edgeJSON(v any) any {
	switch x := v.(type) {
	case rt.Nat, rt.Int, uint8, uint16, uint32, uint64:
		return fmt.Sprint(x)
	case bool, string:
		return x
	}
	rv := reflect.ValueOf(v)
	if rv.Kind() == reflect.Slice {
		out := []any{}
		for i := range rv.Len() {
			out = append(out, edgeJSON(rv.Index(i).Interface()))
		}
		return out
	}
	if rv.Kind() == reflect.Struct && strings.HasPrefix(rv.Type().Name(), "Pair[") {
		out := []any{edgeJSON(rv.Field(0).Interface())}
		snd := rv.Field(1)
		if snd.Kind() == reflect.Struct && strings.HasPrefix(snd.Type().Name(), "Pair[") {
			return append(out, edgeJSON(snd.Interface()).([]any)...)
		}
		return append(out, edgeJSON(snd.Interface()))
	}
	panic(fmt.Sprintf("edgeJSON: %T", v))
}

func edgeRun(fn string, a []any) any {
	nat := func(i int) rt.Nat { return rt.NatFromString(a[i].(string)) }
	in := func(i int) rt.Int { return rt.IntFromString(a[i].(string)) }
	u := func(i int) uint64 { v, _ := nat(i).Uint64(); return v }
	natList := func(i int) []rt.Nat {
		var out []rt.Nat
		for _, s := range a[i].([]any) {
			out = append(out, rt.NatFromString(s.(string)))
		}
		return out
	}
	u64List := func(i int) []uint64 {
		var out []uint64
		for _, n := range natList(i) {
			v, _ := n.Uint64()
			out = append(out, v)
		}
		return out
	}
	switch fn {
	case "u64Ops":
		return edge.U64Ops(u(0), u(1))
	case "u64Shift":
		return edge.U64Shift(u(0), u(1))
	case "u32Shift":
		return edge.U32Shift(uint32(u(0)), uint32(u(1)))
	case "u8Not":
		return edge.U8Not(uint8(u(0)))
	case "u64OfNat":
		return edge.U64OfNat(nat(0))
	case "u64Arith":
		return edge.U64Arith(u(0), u(1))
	case "u64PairsEq":
		return edge.U64PairsEq(u64List(0), u64List(1))
	case "natOps":
		return edge.NatOps(nat(0), nat(1))
	case "natShifts":
		return edge.NatShifts(nat(0), nat(1))
	case "intOps":
		return edge.IntOps(in(0), in(1))
	case "strLen":
		return edge.StrLen(a[0].(string))
	case "pick":
		return edge.Pick(edge.Color(a[0].(string)), nat(1))
	case "swapLoop":
		return edge.SwapLoop(nat(0), nat(1), nat(2))
	case "captureLoop":
		return edge.CaptureLoop(natList(0))
	case "closures":
		return edge.Closures(natList(0))
	case "selfRefs":
		return edge.SelfRefs(natList(0))
	}
	panic(fn)
}

func TestEveryEdgeCaseMatchesLean(t *testing.T) {
	var cases []map[string]any
	readVectors(t, "edge.json", &cases)
	if len(cases) != 71 {
		t.Fatalf("%d cases", len(cases))
	}
	for _, c := range cases {
		fn, args := c["fn"].(string), c["args"].([]any)
		got := edgeJSON(edgeRun(fn, args))
		if !reflect.DeepEqual(got, c["result"]) {
			t.Errorf("%s %v: got %v, want %v", fn, args, got, c["result"])
		}
	}
}
