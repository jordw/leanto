// encoding/json on generated types (FRICTION F6): their MarshalJSON and
// UnmarshalJSON call the codecs, so encoding/json writes and reads exactly
// the codec's JSON (tests/go/codec_test.go checks the codecs against Lean's
// own JSON, tests/vectors/codecs.json). Every value here comes from
// generated code, every expected text from its codec.
package tests

import (
	"bytes"
	"encoding/json"
	"reflect"
	"strings"
	"testing"

	"leanto.gen/examples/cart"
	"leanto.gen/examples/paxos"
	"leanto.gen/fixtures/jsonnames"
	"leanto.gen/fixtures/regress"
	"leanto.gen/fixtures/spike"
	"leanto.gen/rt"
)

// viaEncodingJSON checks that encoding/json writes v as codec does (byte
// for byte with HTML escaping off; json.Marshal's escaped text decodes to
// v), and reads it back to v, into a value of v's dynamic type (a union's
// constructor struct).
func viaEncodingJSON[T any](t *testing.T, codec rt.Codec[T], v T, label string) {
	t.Helper()
	want := codec.Encode(v)
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	if err := enc.Encode(v); err != nil {
		t.Fatalf("%s: Encoder: %v", label, err)
	}
	eq(t, strings.TrimSuffix(buf.String(), "\n"), want, label+": Encoder")
	b, err := json.Marshal(v)
	if err != nil {
		t.Fatalf("%s: Marshal: %v", label, err)
	}
	fromCodec, err := codec.Decode(string(b))
	if err != nil {
		t.Fatalf("%s: the codec cannot decode Marshal's %s: %v", label, b, err)
	}
	eq(t, codec.Encode(fromCodec), want, label+": codec(Marshal)")
	p := reflect.New(reflect.TypeOf(v))
	if err := json.Unmarshal(b, p.Interface()); err != nil {
		t.Fatalf("%s: Unmarshal: %v", label, err)
	}
	back := p.Elem().Interface().(T)
	eq(t, codec.Encode(back), want, label+": Unmarshal")
	eq(t, back, v, label+": Unmarshal")
}

func TestEncodingJSONIsTheCodec(t *testing.T) {
	viaEncodingJSON(t, jsonnames.RateCodec(), jsonnames.MkRate(n(7)), "jsonnames.Rate")
	for i, s := range jsonnames.MkShapes(n(3)) {
		viaEncodingJSON(t, jsonnames.ShapeCodec(), s, "jsonnames.Shape "+string(rune('0'+i)))
	}
	for i := range uint64(3) {
		viaEncodingJSON(t, jsonnames.DirCodec(), jsonnames.MkDir(n(i)), "jsonnames.Dir")
	}
	for _, tier := range []cart.Tier{cart.TierBasic, cart.TierSilver, cart.TierGold} {
		viaEncodingJSON(t, cart.TierCodec(), tier, "cart.Tier "+tier.String())
	}
	for _, l := range []regress.Labeled{regress.MkItem("t<&>"), regress.LabeledBlank{}} {
		viaEncodingJSON(t, regress.LabeledCodec(), l, "regress.Labeled")
	}
	for _, m := range regress.Meters(n(3)) {
		viaEncodingJSON(t, regress.MeterCodec(), m, "regress.Meter")
	}
	// maps, unions and big Nats inside a struct
	cluster := paxos.Simulate(paxosCfg(2), 7, n(40))
	viaEncodingJSON(t, paxos.ClusterCodec(), cluster, "paxos.Cluster")
	// a host struct holding generated values: each is its codec's JSON
	type wire struct {
		Rate  jsonnames.Rate  `json:"rate"`
		Shape jsonnames.Shape `json:"shape"`
	}
	shape := jsonnames.MkShapes(n(1))[2]
	b, err := json.Marshal(wire{jsonnames.MkRate(n(1)), shape})
	if err != nil {
		t.Fatal(err)
	}
	eq(t, string(b), `{"rate":`+jsonnames.RateCodec().Encode(jsonnames.MkRate(n(1)))+`,"shape":`+jsonnames.ShapeCodec().Encode(shape)+`}`)
}

// The json tags are the codec's keys (those encoding/json can spell).
func TestJSONTagsAreCodecKeys(t *testing.T) {
	check := func(label string, v any, text string) {
		t.Helper()
		var keys map[string]any
		if err := json.Unmarshal([]byte(text), &keys); err != nil {
			t.Fatal(err)
		}
		ty := reflect.TypeOf(v)
		for i := range ty.NumField() {
			tag, ok := ty.Field(i).Tag.Lookup("json")
			if !ok {
				continue
			}
			if _, has := keys[tag]; !has {
				t.Errorf("%s: field %s has tag %q, not a key of %s", label, ty.Field(i).Name, tag, text)
			}
		}
	}
	check("cart.LineItem", cart.LineItem{}, cart.LineItemCodec().Encode(cart.LineItem{}))
	check("jsonnames.Rate", jsonnames.MkRate(n(1)), jsonnames.RateCodec().Encode(jsonnames.MkRate(n(1))))
	check("paxos.Cluster", paxos.Simulate(paxosCfg(2), 7, n(5)), paxos.ClusterCodec().Encode(paxos.Simulate(paxosCfg(2), 7, n(5))))
	for _, s := range jsonnames.MkShapes(n(1)) {
		check("jsonnames.Shape", s, jsonnames.ShapeCodec().Encode(s))
	}
}

func TestEncodingJSONErrors(t *testing.T) {
	// a constructor struct reads only its own constructor
	shapes := jsonnames.MkShapes(n(1))
	other := jsonnames.ShapeCodec().Encode(shapes[1])
	p := reflect.New(reflect.TypeOf(shapes[0]))
	err := json.Unmarshal([]byte(other), p.Interface())
	if err == nil || !strings.Contains(err.Error(), "$.tag: ") {
		t.Errorf("another constructor: %v", err)
	}
	// malformed JSON is the codec's DecodeError
	var r jsonnames.Rate
	_, want := jsonnames.RateCodec().Decode(`[]`)
	err = json.Unmarshal([]byte(`[]`), &r)
	if err == nil || want == nil || err.Error() != want.Error() {
		t.Errorf("[]: %v, want %v", err, want)
	}
	// a nil union inside a generated value is an error, not null
	if b, err := json.Marshal(paxos.Packet{Src: n(1), Dst: n(2)}); err == nil || !strings.Contains(err.Error(), "not a value of the Lean type") {
		t.Errorf("nil union in a Packet: %s, %v", b, err)
	}
	// but encoding/json writes a nil union in a slice or a host struct as
	// null, which the codec does not decode
	b, err := json.Marshal([]regress.Labeled{nil})
	if err != nil || string(b) != "[null]" {
		t.Errorf("nil union in a slice: %s, %v", b, err)
	}
	if _, err := rt.ListCodec(regress.LabeledCodec()).Decode(string(b)); err == nil {
		t.Errorf("the codec decoded %s", b)
	}
	// what Go cannot do: a bare nil union is null, and decoding into a union
	// (an interface, also in a slice or a host struct) fails: use the codec
	if b, err := json.Marshal(jsonnames.Shape(nil)); err != nil || string(b) != "null" {
		t.Errorf("bare nil union: %s, %v", b, err)
	}
	var s jsonnames.Shape
	if err := json.Unmarshal([]byte(jsonnames.ShapeCodec().Encode(shapes[0])), &s); err == nil {
		t.Errorf("Unmarshal into an interface succeeded")
	}
	// a generic type refuses, naming its codec
	_, err = json.Marshal(spike.Pair[rt.Nat]{Fst: n(1), Snd: n(2)})
	if err == nil || !strings.Contains(err.Error(), "PairCodec") {
		t.Errorf("generic Marshal: %v", err)
	}
	var pr spike.Pair[rt.Nat]
	if err := json.Unmarshal([]byte(`{}`), &pr); err == nil || !strings.Contains(err.Error(), "PairCodec") {
		t.Errorf("generic Unmarshal: %v", err)
	}
}
