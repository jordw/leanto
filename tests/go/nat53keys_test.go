// Fixtures.Nat53Keys: maps and sets keyed by Nat53 and Int53 (the ids,
// counts and times docs/guide.md recommends them for). summary(s, k) for
// every case of tests/vectors/nat53keys.json (Lean's results,
// tests/vectors/Nat53Keys.lean) must equal Lean's; and Lean's JSON of a
// Store must decode and encode back to the same text.
package tests

import (
	"strconv"
	"testing"

	"leanto.gen/fixtures/nat53keys"
)

func TestNat53Keys(t *testing.T) {
	var v struct {
		Cases  []struct{ S, K, Result string }
		Stores []struct{ S, JSON string }
	}
	readVectors(t, "nat53keys.json", &v)
	for _, c := range v.Cases {
		k, err := strconv.ParseUint(c.K, 10, 64)
		if err != nil {
			t.Fatal(err)
		}
		if got := nat53keys.Summary(c.S, k); got != c.Result {
			t.Errorf("%q %s: got %q, Lean %q", c.S, c.K, got, c.Result)
		}
	}
	for _, c := range v.Stores {
		st, err := nat53keys.StoreCodec().Decode(c.JSON)
		if err != nil {
			t.Fatalf("%s: %v", c.JSON, err)
		}
		if got := nat53keys.StoreCodec().Encode(st); got != c.JSON {
			t.Errorf("encode: got %s, Lean %s", got, c.JSON)
		}
	}
}
