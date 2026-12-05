// What a Go host meets at the boundary with generated code (audit/go
// G12, G17): encoding/json on leanto's types, and equality of maps.
package tests

import (
	"encoding/json"
	"strings"
	"testing"

	"leanto.gen/rt"
)

// Nat and Int marshal as the codecs do; Option, Except and HashMap refuse
// (encoding/json would write {} and read zero values back, silently).
func TestEncodingJSONOnRuntimeTypes(t *testing.T) {
	type wire struct {
		N rt.Nat
		I rt.Int
	}
	big := rt.NatFromString("123456789012345678901234567890")
	text, err := json.Marshal(wire{N: big, I: z(-42)})
	if err != nil {
		t.Fatal(err)
	}
	eq(t, string(text), `{"N":"123456789012345678901234567890","I":"-42"}`)
	eq(t, string(text), `{"N":`+rt.NatCodec().Encode(big)+`,"I":`+rt.IntCodec().Encode(z(-42))+`}`)
	var back wire
	if err := json.Unmarshal(text, &back); err != nil {
		t.Fatal(err)
	}
	eq(t, back.N, big)
	eq(t, back.I, z(-42))
	for _, bad := range []string{`{"N":42}`, `{"N":"042"}`, `{"N":"-1"}`, `{"I":"-0"}`, `{"I":"+1"}`} {
		if err := json.Unmarshal([]byte(bad), &back); err == nil {
			t.Errorf("%s: no error", bad)
		}
	}
	refuse := func(label string, v any) {
		t.Helper()
		_, err := json.Marshal(v)
		if err == nil || !strings.Contains(err.Error(), "use the leanto codecs") {
			t.Errorf("%s: %v", label, err)
		}
	}
	refuse("Option", struct{ O rt.Option[string] }{rt.Some("x")})
	refuse("Except", rt.Ok[string](n(1)))
	refuse("HashMap", rt.HashMap[string, rt.Nat]{}.Insert("a", n(1)))
	var o struct{ O rt.Option[string] }
	if err := json.Unmarshal([]byte(`{"O":"x"}`), &o); err == nil {
		t.Errorf("Option: unmarshalled")
	}
}

// == on maps compares versions; Equal and MapEqual compare entries.
func TestMapEquality(t *testing.T) {
	a := rt.HashMap[string, rt.Nat]{}.Insert("x", n(1)).Insert("y", n(2))
	b := rt.HashMap[string, rt.Nat]{}.Insert("y", n(2)).Insert("x", n(1))
	c := b.Insert("y", n(3))
	if !rt.MapEqual(a, b) || !a.Equal(b, func(x, y rt.Nat) bool { return x == y }) {
		t.Errorf("maps with the same entries are not Equal")
	}
	if rt.MapEqual(a, c) || rt.MapEqual(a, a.Erase("x")) {
		t.Errorf("maps with different entries are Equal")
	}
	if !rt.MapEqual(b, b.Insert("z", n(0)).Erase("z")) {
		t.Errorf("an old version and an undone update are not Equal")
	}
}
