// Fixtures.NestedFold: lists built by `::` in folds and loops nested in one
// another (Leanto/InPlace.lean). CheckAt(w, n) for every case of
// tests/vectors/nestedfold.json (Lean's results,
// tests/vectors/NestedFold.lean) must equal Lean's.
package tests

import (
	"strconv"
	"testing"

	"leanto.gen/fixtures/nestedfold"
)

func TestNestedFold(t *testing.T) {
	var v struct {
		Cases []struct{ W, N, Result string }
	}
	readVectors(t, "nestedfold.json", &v)
	if len(v.Cases) == 0 {
		t.Fatal("no cases")
	}
	for _, c := range v.Cases {
		n, err := strconv.ParseUint(c.N, 10, 64)
		if err != nil {
			t.Fatal(err)
		}
		if got := nestedfold.CheckAt(c.W, n); got != c.Result {
			t.Errorf("%s %s: got %q, Lean %q", c.W, c.N, got, c.Result)
		}
	}
}
