// Nat.Shr on rt directly (runtime/go/rt/rt.go): n >>> m for the boundary
// cases of tests/vectors/natshr.json, Lean's results (tests/vectors/NatShr.lean).
// The values run from 0 to 2^1000+7 and the shift counts from 0 to 2^64+7,
// with counts around 2^32 (where Shr once returned 0 for any count above
// 2^32-1) and around the bit lengths of the values, so a shift that is
// exact, a shift past the value's bit length, and a count that is a big Nat
// are each checked against Lean. The divergence that was fixed needed a value
// of more than 2^32 bits (512 MiB): no such value is in this table, so this
// test pins the boundary but does not by itself reproduce that case.
package tests

import (
	"testing"

	"leanto.gen/rt"
)

func TestNatShr(t *testing.T) {
	var v struct {
		Cases []struct{ N, M, Result string }
	}
	readVectors(t, "natshr.json", &v)
	if len(v.Cases) == 0 {
		t.Fatal("no cases")
	}
	for _, c := range v.Cases {
		n := rt.NatFromString(c.N)
		m := rt.NatFromString(c.M)
		got := n.Shr(m)
		if got.String() != c.Result {
			t.Errorf("%s >>> %s: got %s, Lean %s", c.N, c.M, got, c.Result)
			continue
		}
		// one representation per value: the result is == to the parsed value
		if got != rt.NatFromString(c.Result) {
			t.Errorf("%s >>> %s: %s has more than one representation", c.N, c.M, c.Result)
		}
	}
}
