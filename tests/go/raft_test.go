// Raft (Examples/Raft.lean; port of tests/ts/raft.test.ts): the protocol and
// its simulated cluster are generated from Lean. Every run must match Lean's
// own run of the same seed exactly (tests/vectors/raft.json, from
// tests/vectors/Raft.lean).
package tests

import (
	"fmt"
	"testing"

	"leanto.gen/examples/raft"
)

var raftInputs = []string{"size", "timeoutPct", "heartbeatPct", "clientPct", "crashPct", "partitionPct",
	"dropPct", "dupPct", "seed", "steps"}

func raftConfig(r map[string]any) raft.Config {
	s := func(k string) string { return r[k].(string) }
	return raft.Config{
		Size: natOf(s("size")), TimeoutPct: natOf(s("timeoutPct")), HeartbeatPct: natOf(s("heartbeatPct")),
		ClientPct: natOf(s("clientPct")), CrashPct: natOf(s("crashPct")),
		PartitionPct: natOf(s("partitionPct")), DropPct: natOf(s("dropPct")), DupPct: natOf(s("dupPct")),
	}
}

func raftSummary(c raft.Cluster) map[string]any {
	leaders := [][]string{}
	for _, p := range raft.ClusterLeaders(c) {
		leaders = append(leaders, []string{p.Fst.String(), p.Snd.String()})
	}
	terms, logSizes, committed := []string{}, []string{}, [][]string{}
	for _, nd := range c.Nodes {
		terms = append(terms, nd.CurrentTerm.String())
		logSizes = append(logSizes, fmt.Sprint(len(nd.Log)))
		es := []string{}
		for _, e := range raft.NodeCommitted(nd) {
			es = append(es, fmt.Sprintf("%v:%s", e.Term, e.Cmd))
		}
		committed = append(committed, es)
	}
	return map[string]any{
		"leaders": leaders, "terms": terms, "committed": committed, "logSizes": logSizes,
		"delivered": c.Delivered.String(), "dropped": c.Dropped.String(), "duplicated": c.Duplicated.String(),
		"crashes": c.Crashes.String(), "partitions": c.Partitions.String(), "requests": c.Requests.String(),
		"inflight": fmt.Sprint(len(c.Inflight)), "finalSeed": fmt.Sprint(c.Seed),
		"electionSafety": raft.ClusterElectionSafety(c), "logMatching": raft.ClusterLogMatching(c),
		"stateMachineSafety": raft.ClusterStateMachineSafety(c),
		"leaderCompleteness": raft.ClusterLeaderCompleteness(c),
	}
}

func TestGeneratedRaftReproducesEveryLeanRunExactly(t *testing.T) {
	var runs []map[string]any
	readVectors(t, "raft.json", &runs)
	if len(runs) != 180 {
		t.Fatalf("%d runs", len(runs))
	}
	for _, r := range runs {
		c := raft.Simulate(raftConfig(r), u64Of(r["seed"].(string)), natOf(r["steps"].(string)))
		got := raftSummary(c)
		for _, k := range raftInputs {
			got[k] = r[k]
		}
		sameJSON(t, got, r, fmt.Sprintf("size %v seed %v steps %v", r["size"], r["seed"], r["steps"]))
	}
}

func TestRaftRunsElectLeadersCommitEntriesAndStaySafeOnMoreSeeds(t *testing.T) {
	cfg := raft.Config{
		Size: n(5), TimeoutPct: n(3), HeartbeatPct: n(8), ClientPct: n(5), CrashPct: n(1),
		PartitionPct: n(1), DropPct: n(10), DupPct: n(5),
	}
	committed := 0
	for seed := range uint64(200) {
		c := raft.Simulate(cfg, seed, n(800))
		s := raftSummary(c)
		if !(s["electionSafety"].(bool) && s["logMatching"].(bool) && s["stateMachineSafety"].(bool) &&
			s["leaderCompleteness"].(bool)) {
			t.Errorf("seed %d: unsafe", seed)
		}
		if len(s["leaders"].([][]string)) == 0 {
			t.Errorf("seed %d: no leader", seed)
		}
		if len(c.Committed) > 0 {
			committed++
		}
	}
	if committed < 190 {
		t.Errorf("only %d of 200 runs committed entries", committed)
	}
}
