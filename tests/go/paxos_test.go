// Single-decree Paxos (Examples/Paxos.lean; port of tests/ts/paxos.test.ts):
// the protocol and its simulated cluster are generated from Lean. Every run
// must match Lean's own run of the same seed exactly (tests/vectors/paxos.json,
// from tests/vectors/Paxos.lean).
package tests

import (
	"fmt"
	"testing"

	"leanto.gen/examples/paxos"
	"leanto.gen/rt"
)

func paxosChosen(c paxos.Cluster) []any {
	var out []any
	for _, v := range paxos.ClusterChosen(c) {
		if s, ok := v.Get(); ok {
			out = append(out, s)
		} else {
			out = append(out, nil)
		}
	}
	return out
}

func TestGeneratedPaxosReproducesEveryLeanRunExactly(t *testing.T) {
	var runs []map[string]any
	readVectors(t, "paxos.json", &runs)
	if len(runs) != 240 {
		t.Fatalf("%d runs", len(runs))
	}
	for _, r := range runs {
		s := func(k string) string { return r[k].(string) }
		cfg := paxos.Config{Size: natOf(s("size")), DropPct: natOf(s("dropPct")), TimeoutPct: natOf(s("timeoutPct"))}
		c := paxos.Simulate(cfg, u64Of(s("seed")), natOf(s("steps")))
		ballots := []string{}
		for _, nd := range c.Nodes {
			ballots = append(ballots, nd.Ballot.Round.String())
		}
		got := map[string]any{
			"size": s("size"), "dropPct": s("dropPct"), "timeoutPct": s("timeoutPct"), "seed": s("seed"),
			"steps": s("steps"), "chosen": paxosChosen(c), "agrees": paxos.ClusterAgrees(c),
			"delivered": c.Delivered.String(), "dropped": c.Dropped.String(),
			"inflight": fmt.Sprint(len(c.Inflight)), "finalSeed": fmt.Sprint(c.Seed), "ballots": ballots,
		}
		sameJSON(t, got, r, fmt.Sprintf("size %s seed %s steps %s", s("size"), s("seed"), s("steps")))
	}
}

func TestPaxosAgreementHoldsOnManyMoreSeedsThanTheVectorsCover(t *testing.T) {
	cfg := paxos.Config{Size: n(5), DropPct: n(20), TimeoutPct: n(5)}
	for seed := range uint64(500) {
		c := paxos.Simulate(cfg, seed, rt.NatOf(600))
		if !paxos.ClusterAgrees(c) {
			t.Errorf("seed %d: %v", seed, paxos.ClusterChosen(c))
		}
	}
}
