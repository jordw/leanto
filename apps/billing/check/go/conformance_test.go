// Conformance: every seeded simulation in vectors/billing.json, computed by
// Lean, must come out the same from the generated Go.
package check

import (
	"encoding/json"
	"os"
	"strconv"
	"testing"

	"leanto.gen/billing"
	"leanto.gen/rt"
)

type vector struct {
	Seed    string `json:"seed"`
	FailPct string `json:"failPct"`
	Steps   string `json:"steps"`
	Summary string `json:"summary"`
}

func TestSimulatedRunsMatchLean(t *testing.T) {
	data, err := os.ReadFile("../../vectors/billing.json")
	if err != nil {
		t.Fatal(err)
	}
	var vs []vector
	if err := json.Unmarshal(data, &vs); err != nil {
		t.Fatal(err)
	}
	for _, v := range vs {
		seed, err := strconv.ParseUint(v.Seed, 10, 64)
		if err != nil {
			t.Fatal(err)
		}
		got := billing.RunSummary(billing.Simulate(seed, rt.NatFromString(v.FailPct), rt.NatFromString(v.Steps)))
		if got != v.Summary {
			t.Fatalf("seed %s, %s steps differs from Lean", v.Seed, v.Steps)
		}
	}
}
