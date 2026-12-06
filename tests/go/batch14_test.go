// Fixtures.Batch14 (v0.4 plan item 14: HashMap.alter/modify, lambdas in an
// array literal and returning lambdas, recursion through Option.map, fun (k, _),
// subscripted locals, a field named out, a constructor named like its type):
// summary(s, k) for every case of tests/vectors/batch14.json (Lean's results,
// tests/vectors/Batch14.lean) must equal Lean's.
package tests

import (
	"testing"

	"leanto.gen/fixtures/batch14"
	"leanto.gen/rt"
)

func TestBatch14(t *testing.T) {
	var v struct {
		Cases []struct{ S, K, Result string }
	}
	readVectors(t, "batch14.json", &v)
	for _, c := range v.Cases {
		if got := batch14.Summary(c.S, rt.NatFromString(c.K)); got != c.Result {
			t.Errorf("%q %s: got %q, Lean %q", c.S, c.K, got, c.Result)
		}
	}
}
