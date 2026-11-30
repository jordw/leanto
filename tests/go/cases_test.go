// Fixtures/Cases.lean, replayed by name (port of tests/ts/cases.test.ts):
// `Run(which, arg)` must give Lean's result for every case in
// tests/vectors/cases.json.
package tests

import (
	"encoding/json"
	"os"
	"testing"

	"leanto.gen/fixtures/cases"
)

func TestNamedCasesReproduceLean(t *testing.T) {
	data, err := os.ReadFile("../vectors/cases.json")
	if err != nil {
		t.Fatal(err)
	}
	var vs []struct{ Which, Arg, Result string }
	if err := json.Unmarshal(data, &vs); err != nil {
		t.Fatal(err)
	}
	for _, c := range vs {
		if got := cases.Run(c.Which, c.Arg); got != c.Result {
			t.Errorf("%s(%q) = %q, Lean gives %q", c.Which, c.Arg, got, c.Result)
		}
	}
}
