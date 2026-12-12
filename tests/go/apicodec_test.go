// The API JSON codecs (docs/proposals/api-json.md, `--json api`) against Lean's
// own vectors: every case of tests/vectors/apicodecs.json (from
// tests/vectors/ApiCodecs.lean, written by Leanto.EncodeApiJson and
// DecodeApiJson) is replayed through the generated tests/go/apigen tree, as
// tests/py/apicodec_test.py does.
//
//	encode: the value the kind and args name encodes to the JSON text exactly,
//	  and that text decodes back to the value;
//	decode: the JSON text is accepted, and the decoded value encodes to Lean's text;
//	reject: the JSON text is rejected with a *rt.DecodeError whose text is Lean's.
package tests

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"slices"
	"testing"

	"leanto.test/apigen/fixtures/apijson"
	"leanto.test/apigen/rt"
)

// apiVector is one case of tests/vectors/apicodecs.json.
type apiVector struct {
	Op    string   `json:"op"`
	Kind  string   `json:"kind"`
	Args  []string `json:"args"`
	Type  string   `json:"type"`
	JSON  string   `json:"json"`
	Value string   `json:"value"`
	Error string   `json:"error"`
}

// apiRoundTrip checks an encode case: v encodes to text exactly, and text
// decodes back to a value that encodes to text again.
func apiRoundTrip[T any](c rt.Codec[T], v T, text string) error {
	if got := c.Encode(v); got != text {
		return fmt.Errorf("encode: got %s, want %s", got, text)
	}
	back, err := rt.ApiDecode(c, text)
	if err != nil {
		return fmt.Errorf("decode(Lean's JSON): %w", err)
	}
	if got := c.Encode(back); got != text {
		return fmt.Errorf("encode(decode(Lean's JSON)): got %s, want %s", got, text)
	}
	return nil
}

// apiReencode decodes text with c and encodes the value again.
func apiReencode[T any](c rt.Codec[T], text string) (string, error) {
	v, err := rt.ApiDecode(c, text)
	if err != nil {
		return "", err
	}
	return c.Encode(v), nil
}

// apiDecodeAs is the API decoder of the Lean type typ, re-encoded.
func apiDecodeAs(typ, text string) (string, error) {
	switch typ {
	case "bytes":
		return apiReencode(apijson.BytesApiCodec(), text)
	case "counts":
		return apiReencode(apijson.CountsApiCodec(), text)
	case "dict":
		return apiReencode(apijson.DictApiCodec(), text)
	case "event":
		return apiReencode(apijson.EventApiCodec(), text)
	case "stock":
		return apiReencode(apijson.StockApiCodec(), text)
	case "mixed":
		return apiReencode(apijson.MixedApiCodec(), text)
	case "labels":
		return apiReencode(apijson.LabelsApiCodec(), text)
	}
	return "", fmt.Errorf("no Go codec for %s", typ)
}

// The values of tests/vectors/ApiCodecs.lean's sampleStock, sampleMixed and encCase kinds.

func apiStock(arg string) apijson.Stock {
	if arg != "0" {
		return apijson.Stock{Sku: "", Qty: 0, Total: 0, Wide: 0, Big: rt.NatOf(0),
			Tags: rt.EmptyMap[string, rt.Nat](), ByID: rt.EmptyMap[rt.Nat, uint16](),
			Levels: rt.TreeOfEntries([]rt.Pair[string, uint8](nil)), Note: rt.None[string](), Lvl: apijson.LevelLow}
	}
	return apijson.Stock{Sku: "a-1", Qty: 7, Total: 250, Wide: 4294967295,
		Big:    rt.NatFromString("1180591620717411303424"),
		Tags:   rt.MapOf(map[string]rt.Nat{"zeta": rt.NatOf(1), "alpha": rt.NatOf(2), "Éclair": rt.NatOf(3)}),
		ByID:   rt.MapOf(map[rt.Nat]uint16{rt.NatOf(10): 65535, rt.NatOf(2): 0}),
		Levels: rt.TreeOfEntries([]rt.Pair[string, uint8]{{Fst: "b", Snd: 255}, {Fst: "a", Snd: 0}}),
		Note:   rt.Some("x\"y\n"), Lvl: apijson.LevelHigh}
}

func apiEvent(arg string) apijson.Event {
	switch arg {
	case "added":
		return apijson.EventAdded{Item: apiStock("0")}
	case "bumped":
		return apijson.EventBumped{Amount: 255}
	}
	return apijson.EventGone{}
}

func apiMixed(arg string) apijson.Mixed {
	if arg == "0" {
		return apijson.Mixed{Pair: rt.PairOf(uint8(255), uint64(9007199254740991)),
			Res: rt.Ok[string, uint16](65535), Opt: rt.Some(uint8(3)), Units: rt.Some(rt.Unit{}),
			List: []uint32{0, 4294967295}}
	}
	return apijson.Mixed{Pair: rt.PairOf(uint8(0), uint64(0)), Res: rt.Err[uint16]("bad"),
		Opt: rt.None[uint8](), Units: rt.None[rt.Unit](), List: []uint32{}}
}

func apiBytes(arg string) apijson.Bytes {
	if arg == "max" {
		return apijson.Bytes{A: 255, B: 65535, C: 4294967295}
	}
	return apijson.Bytes{}
}

func apiCounts(arg string) apijson.Counts {
	if arg == "max" {
		return apijson.Counts{N: 9007199254740991, I: -9007199254740991}
	}
	return apijson.Counts{}
}

// apiEncodeCase runs an encode case: the value that kind and args name.
func apiEncodeCase(kind string, args []string, text string) error {
	switch kind {
	case "stock":
		return apiRoundTrip(apijson.StockApiCodec(), apiStock(args[0]), text)
	case "event":
		return apiRoundTrip(apijson.EventApiCodec(), apiEvent(args[0]), text)
	case "mixed":
		return apiRoundTrip(apijson.MixedApiCodec(), apiMixed(args[0]), text)
	case "bytes":
		return apiRoundTrip(apijson.BytesApiCodec(), apiBytes(args[0]), text)
	case "counts":
		return apiRoundTrip(apijson.CountsApiCodec(), apiCounts(args[0]), text)
	case "dict":
		m := map[string]uint8{"b": 1, "a": 255, "é": 7}
		if len(args) > 0 && args[0] == "keys" {
			m = map[string]uint8{"9": 1, "10": 2, "b": 3, "007": 4, "-1": 5, "2147483648": 6}
		}
		return apiRoundTrip(apijson.DictApiCodec(), apijson.Dict{M: rt.MapOf(m)}, text)
	}
	return fmt.Errorf("no Go builder for %s", kind)
}

// TestApiCodecsAgreeWithLean replays every case of tests/vectors/apicodecs.json.
func TestApiCodecsAgreeWithLean(t *testing.T) {
	raw, err := os.ReadFile("../vectors/apicodecs.json")
	if err != nil {
		t.Fatal(err)
	}
	var vs []apiVector
	if err := json.Unmarshal(raw, &vs); err != nil {
		t.Fatal(err)
	}
	if len(vs) == 0 {
		t.Fatal("no vectors")
	}
	var kinds []string
	for _, v := range vs {
		switch v.Op {
		case "encode":
			if !slices.Contains(kinds, v.Kind) {
				kinds = append(kinds, v.Kind)
			}
			if err := apiEncodeCase(v.Kind, v.Args, v.JSON); err != nil {
				t.Errorf("encode %s %v: %v", v.Kind, v.Args, err)
			}
		case "decode":
			got, err := apiDecodeAs(v.Type, v.JSON)
			if err != nil {
				t.Errorf("decode %s %s: %v", v.Type, v.JSON, err)
			} else if got != v.Value {
				t.Errorf("decode %s %s: got %s, want %s", v.Type, v.JSON, got, v.Value)
			}
		case "reject":
			_, err := apiDecodeAs(v.Type, v.JSON)
			var de *rt.DecodeError
			switch {
			case err == nil:
				t.Errorf("reject %s %s: accepted, want %q", v.Type, v.JSON, v.Error)
			case !errors.As(err, &de):
				t.Errorf("reject %s %s: %v is no *rt.DecodeError", v.Type, v.JSON, err)
			case err.Error() != v.Error:
				t.Errorf("reject %s %s: got %q, want %q", v.Type, v.JSON, err.Error(), v.Error)
			}
		default:
			t.Fatalf("unknown op %s", v.Op)
		}
	}
	want := []string{"stock", "event", "mixed", "bytes", "counts", "dict"}
	for _, k := range want {
		if !slices.Contains(kinds, k) {
			t.Errorf("no encode vector of kind %s", k)
		}
	}
}

// Lean's parser turns a lone surrogate into U+FFFD, escaped or raw (the raw
// form is the surrogate's UTF-8 bytes, CESU-8, in the text).
func TestApiCodecsRawLoneSurrogate(t *testing.T) {
	text := "{\"m\":{\"\xed\xa0\x80\":1}}"
	got, err := apiDecodeAs("dict", text)
	if err != nil {
		t.Fatal(err)
	}
	if want := `{"m":{"�":1}}`; got != want {
		t.Errorf("raw lone surrogate: got %s, want %s", got, want)
	}
}
