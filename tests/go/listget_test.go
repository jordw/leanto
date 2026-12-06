// Fixtures.ListGet (`xs[i]?` on a List, once an O(i)
// loop): summary(s, k) for every case of
// tests/vectors/listget.json, computed by Lean with the library functions
// (tests/vectors/ListGet.lean), must equal Lean's result.
package tests

import (
	"testing"

	"leanto.gen/fixtures/listget"
	"leanto.gen/rt"
)

func TestListGet(t *testing.T) {
	var cases []struct{ S, K, Result string }
	readVectors(t, "listget.json", &cases)
	for _, c := range cases {
		if got := listget.Summary(c.S, rt.NatFromString(c.K)); got != c.Result {
			t.Errorf("%q %s: got %q, Lean %q", c.S, c.K, got, c.Result)
		}
	}
}
