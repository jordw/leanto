// The semantics every runtime must preserve (docs/design.md §3.4;
// Fixtures/Semantics.lean), replayed from tests/vectors/semantics.json, whose
// expected values Lean computed (tests/vectors/Semantics.lean): Nat truncating
// subtraction, division and modulo by zero, Euclidean Int division, UIntN
// wrapping and shifts modulo the width, unsigned UInt64 above 2^63,
// String.length in code points, an enum switch into a join point,
// simultaneous assignment, and closures built in loops.
package tests

import (
	"fmt"
	"reflect"
	"strconv"
	"strings"
	"testing"

	"leanto.gen/fixtures/semantics"
	"leanto.gen/rt"
)

// semColor is the Color named s (an enum is a sealed struct: its codec
// reads the name).
func semColor(s string) semantics.Color {
	c, err := semantics.ColorCodec().Decode(strconv.Quote(s))
	if err != nil {
		panic(err)
	}
	return c
}

// semJSON is a result as the vectors encode it: numbers as decimal strings,
// a right-nested Pair as a flat array.
func semJSON(v any) any {
	switch x := v.(type) {
	case rt.Nat, rt.Int, uint8, uint16, uint32, uint64:
		return fmt.Sprint(x)
	case bool, string:
		return x
	case rune: // a Char
		return string(x)
	}
	rv := reflect.ValueOf(v)
	if rv.Kind() == reflect.Struct && strings.HasPrefix(rv.Type().Name(), "Option[") {
		r := rv.MethodByName("Get").Call(nil)
		if !r[1].Bool() {
			return nil
		}
		return semJSON(r[0].Interface())
	}
	if rv.Kind() == reflect.Slice {
		out := []any{}
		for i := range rv.Len() {
			out = append(out, semJSON(rv.Index(i).Interface()))
		}
		return out
	}
	if rv.Kind() == reflect.Struct && strings.HasPrefix(rv.Type().Name(), "Pair[") {
		out := []any{semJSON(rv.Field(0).Interface())}
		snd := rv.Field(1)
		if snd.Kind() == reflect.Struct && strings.HasPrefix(snd.Type().Name(), "Pair[") {
			return append(out, semJSON(snd.Interface()).([]any)...)
		}
		return append(out, semJSON(snd.Interface()))
	}
	panic(fmt.Sprintf("semJSON: %T", v))
}

// semRun calls the generated function a case names; ok is false for an
// unknown fn.
func semRun(fn string, a []any) (res any, ok bool) {
	nat := func(i int) rt.Nat { return natOf(a[i].(string)) }
	in := func(i int) rt.Int { return rt.IntFromString(a[i].(string)) }
	u := func(i int) uint64 { return u64Of(a[i].(string)) }
	u8 := func(i int) uint8 { return uint8(u(i)) }
	u16 := func(i int) uint16 { return uint16(u(i)) }
	u32 := func(i int) uint32 { return uint32(u(i)) }
	natList := func(i int) []rt.Nat {
		out := []rt.Nat{}
		for _, s := range a[i].([]any) {
			out = append(out, natOf(s.(string)))
		}
		return out
	}
	u64List := func(i int) []uint64 {
		out := []uint64{}
		for _, s := range a[i].([]any) {
			out = append(out, u64Of(s.(string)))
		}
		return out
	}
	ch := func(i int) rune { return []rune(a[i].(string))[0] }
	chList := func(i int) []rune {
		out := []rune{}
		for _, s := range a[i].([]any) {
			out = append(out, []rune(s.(string))[0])
		}
		return out
	}
	str := func(i int) string { return a[i].(string) }
	switch fn {
	case "strChars":
		return semantics.StrChars(str(0)), true
	case "strOfChars":
		return semantics.StrOfChars(chList(0)), true
	case "strUpper":
		return semantics.StrUpper(str(0)), true
	case "strPush":
		return semantics.StrPush(str(0), ch(1)), true
	case "strSplitOn":
		return semantics.StrSplitOn(str(0), str(1)), true
	case "charsOps":
		return semantics.CharsOps(str(0), ch(1)), true
	case "charCode":
		return semantics.CharCode(ch(0)), true
	case "charOfNat":
		return semantics.CharOfNat(nat(0)), true
	case "charCmp":
		return semantics.CharCmp(ch(0), ch(1)), true
	case "charVsLits":
		return semantics.CharVsLits(ch(0)), true
	case "charClass":
		return semantics.CharClass(ch(0)), true
	case "charCase":
		return semantics.CharCase(ch(0)), true
	case "bangs":
		return semantics.Bangs(natList(0), nat(1)), true
	case "arrBang":
		strs := []string{}
		for _, s := range a[0].([]any) {
			strs = append(strs, s.(string))
		}
		return semantics.ArrBang(strs, nat(1)), true
	case "optBang":
		if a[0] == nil {
			return semantics.OptBang(rt.None[rt.Int]()), true
		}
		return semantics.OptBang(rt.Some(in(0))), true
	case "panicStr":
		return semantics.PanicStr(nat(0)), true
	case "panicTail":
		return semantics.PanicTail(natList(0)), true
	case "panicChar":
		return semantics.PanicChar(str(0)), true
	case "setOps":
		ints := func(i int) []rt.Int {
			out := []rt.Int{}
			for _, s := range a[i].([]any) {
				out = append(out, rt.IntFromString(s.(string)))
			}
			return out
		}
		return semantics.SetOps(ints(0), ints(1)), true
	case "setAlgebra", "mapAlgebra", "valueKeys", "orderFree":
		ints := func(i int) []rt.Int {
			out := []rt.Int{}
			for _, s := range a[i].([]any) {
				out = append(out, rt.IntFromString(s.(string)))
			}
			return out
		}
		pairs := func(i int) []rt.Pair[rt.Int, rt.Nat] {
			out := []rt.Pair[rt.Int, rt.Nat]{}
			for _, p := range a[i].([]any) {
				kv := p.([]any)
				out = append(out, rt.PairOf(rt.IntFromString(kv[0].(string)), rt.NatFromString(kv[1].(string))))
			}
			return out
		}
		qs := []rt.Pair[string, rt.Nat]{}
		if fn == "valueKeys" || fn == "orderFree" {
			for _, p := range a[1].([]any) {
				kv := p.([]any)
				qs = append(qs, rt.PairOf(kv[0].(string), rt.NatFromString(kv[1].(string))))
			}
		}
		if fn == "valueKeys" {
			return semantics.ValueKeys(pairs(0), qs), true
		}
		if fn == "orderFree" {
			return semantics.OrderFree(ints(0), qs), true
		}
		if fn == "setAlgebra" {
			return semantics.SetAlgebra(ints(0), ints(1)), true
		}
		return semantics.MapAlgebra(pairs(0), pairs(1)), true
	case "distinctChars":
		return semantics.DistinctChars(str(0)), true
	case "foldrOps":
		return semantics.FoldrOps(natList(0)), true
	case "idxOps":
		ints := []rt.Int{}
		for _, s := range a[0].([]any) {
			ints = append(ints, rt.IntFromString(s.(string)))
		}
		return semantics.IdxOps(ints), true
	case "natArith":
		return semantics.NatArith(nat(0), nat(1)), true
	case "natCmp":
		return semantics.NatCmp(nat(0), nat(1)), true
	case "natShifts":
		return semantics.NatShifts(nat(0), nat(1)), true
	case "natBits":
		return semantics.NatBits(nat(0), nat(1)), true
	case "natPow":
		return semantics.NatPow(nat(0), nat(1)), true
	case "intArith":
		return semantics.IntArith(in(0), in(1)), true
	case "intCmp":
		return semantics.IntCmp(in(0), in(1)), true
	case "intUnary":
		return semantics.IntUnary(in(0)), true
	case "u8Arith":
		return semantics.U8Arith(u8(0), u8(1)), true
	case "u8Bits":
		return semantics.U8Bits(u8(0), u8(1)), true
	case "u8Cmp":
		return semantics.U8Cmp(u8(0), u8(1)), true
	case "u8Unary":
		return semantics.U8Unary(u8(0)), true
	case "u8OfNat":
		return semantics.U8OfNat(nat(0)), true
	case "u16Arith":
		return semantics.U16Arith(u16(0), u16(1)), true
	case "u16Bits":
		return semantics.U16Bits(u16(0), u16(1)), true
	case "u16Cmp":
		return semantics.U16Cmp(u16(0), u16(1)), true
	case "u16Unary":
		return semantics.U16Unary(u16(0)), true
	case "u16OfNat":
		return semantics.U16OfNat(nat(0)), true
	case "u32Arith":
		return semantics.U32Arith(u32(0), u32(1)), true
	case "u32Bits":
		return semantics.U32Bits(u32(0), u32(1)), true
	case "u32Cmp":
		return semantics.U32Cmp(u32(0), u32(1)), true
	case "u32Unary":
		return semantics.U32Unary(u32(0)), true
	case "u32OfNat":
		return semantics.U32OfNat(nat(0)), true
	case "u64Arith":
		return semantics.U64Arith(u(0), u(1)), true
	case "u64Bits":
		return semantics.U64Bits(u(0), u(1)), true
	case "u64Cmp":
		return semantics.U64Cmp(u(0), u(1)), true
	case "u64Unary":
		return semantics.U64Unary(u(0)), true
	case "u64OfNat":
		return semantics.U64OfNat(nat(0)), true
	case "u64PairsEq":
		return semantics.U64PairsEq(u64List(0), u64List(1)), true
	case "strLen":
		return semantics.StrLen(a[0].(string)), true
	case "pick":
		return semantics.Pick(semColor(a[0].(string)), nat(1)), true
	case "swapLoop":
		return semantics.SwapLoop(nat(0), nat(1), nat(2)), true
	case "captureLoop":
		return semantics.CaptureLoop(natList(0)), true
	case "closures":
		return semantics.Closures(natList(0)), true
	case "selfRefs":
		return semantics.SelfRefs(natList(0)), true
	case "adders":
		return semantics.Adders(natList(0), nat(1)), true
	case "pickers":
		return semantics.Pickers(natList(0), nat(1)), true
	}
	return nil, false
}

func TestEverySemanticsCaseMatchesLean(t *testing.T) {
	var cases []map[string]any
	readVectors(t, "semantics.json", &cases)
	if len(cases) <= 7000 {
		t.Fatalf("only %d cases", len(cases))
	}
	for _, c := range cases {
		fn, args := c["fn"].(string), c["args"].([]any)
		res, ok := semRun(fn, args)
		if !ok {
			t.Errorf("unknown fn %s", fn)
			continue
		}
		if got := semJSON(res); !reflect.DeepEqual(got, c["result"]) {
			t.Errorf("%s %v: got %v, want %v", fn, args, got, c["result"])
		}
	}
}
