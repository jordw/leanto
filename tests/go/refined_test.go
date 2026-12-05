// Decoders of refined types (Fixtures.Refined, audit finding H5; port of
// tests/ts/refined.test.ts): every case of tests/vectors/refined.json (Lean's
// verdicts, tests/vectors/Refined.lean) is decoded; a value Lean has must
// decode, encode back to the same text and give Lean's result; JSON no Lean
// value encodes to must fail with the DecodeError message Lean gives.
package tests

import (
	"encoding/json"
	"errors"
	"os"
	"testing"

	"leanto.gen/fixtures/refined"
	"leanto.gen/rt"
)

// refinedCase decodes json, and either encodes the value back with the
// function's result (ok) or gives the decoder's error.
type refinedCase func(text string) (back string, result any, err error)

func refinedType[T any](c rt.Codec[T], f func(T) any) refinedCase {
	return func(text string) (string, any, error) {
		v, err := c.Decode(text)
		if err != nil {
			return "", nil, err
		}
		var r any
		if f != nil {
			r = f(v)
		}
		return c.Encode(v), r, nil
	}
}

func TestRefinedDecoders(t *testing.T) {
	data, err := os.ReadFile("../vectors/refined.json")
	if err != nil {
		t.Fatal(err)
	}
	var cases []struct {
		Type   string  `json:"type"`
		JSON   string  `json:"json"`
		Result any     `json:"result"`
		Error  *string `json:"error"`
	}
	if err := json.Unmarshal(data, &cases); err != nil {
		t.Fatal(err)
	}
	xs := []rt.Nat{n(10), n(20), n(30), n(40)}
	types := map[string]refinedCase{
		"Table":  refinedType(refined.TableCodec(), func(v refined.Table) any { return refined.AtCursor(v).String() }),
		"Grid":   refinedType[refined.Grid](refined.GridCodec(), nil),
		"Pos":    refinedType(refined.PosCodec(), func(v refined.Pos) any { return refined.PosFact(v) }),
		"Range":  refinedType(refined.RangeCodec(), func(v refined.Range) any { return refined.RangeWidth(v).String() }),
		"Cursor": refinedType(refined.CursorCodec(), func(v refined.Cursor) any { return refined.CursorAt(xs, v).String() }),
		"Evens":  refinedType[refined.Evens](refined.EvensCodec(), nil),
		"Shape":  refinedType(refined.ShapeCodec(), func(v refined.Shape) any { return refined.ShapeArea(v).String() }),
		"Boxes":  refinedType[refined.Boxes](refined.BoxesCodec(), nil),
	}
	if len(cases) == 0 {
		t.Fatal("no cases")
	}
	for _, c := range cases {
		back, result, err := types[c.Type](c.JSON)
		if c.Error != nil {
			var de *rt.DecodeError
			if !errors.As(err, &de) || de.Error() != *c.Error {
				t.Errorf("%s %s: got %v, want DecodeError %q", c.Type, c.JSON, err, *c.Error)
			}
			continue
		}
		if err != nil {
			t.Errorf("%s %s: %v", c.Type, c.JSON, err)
			continue
		}
		if back != c.JSON || result != c.Result {
			t.Errorf("%s %s: encoded back as %s with result %v, want result %v", c.Type, c.JSON, back, result, c.Result)
		}
	}
}
