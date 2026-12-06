// Fixtures.ArrayFind (Array.find?, findSome?, findRev?, findSomeRev?, once
// rejected as "types as values"): summary(s, k) for every case of
// tests/vectors/arrayfind.json, computed by Lean with the library functions
// (tests/vectors/ArrayFind.lean), must equal Lean's result.
package tests

import (
	"testing"

	"leanto.gen/fixtures/arrayfind"
	"leanto.gen/rt"
)

func TestArrayFind(t *testing.T) {
	var cases []struct{ S, K, Result string }
	readVectors(t, "arrayfind.json", &cases)
	for _, c := range cases {
		if got := arrayfind.Summary(c.S, rt.NatFromString(c.K)); got != c.Result {
			t.Errorf("%q %s: got %q, Lean %q", c.S, c.K, got, c.Result)
		}
	}
}
