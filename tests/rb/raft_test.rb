# frozen_string_literal: true

# Raft (Examples/Raft.lean; port of tests/ts/raft.test.ts): the protocol and
# its simulated cluster are generated from Lean. Every run must match Lean's own
# run of the same seed exactly (tests/vectors/raft.json, from
# tests/vectors/Raft.lean).
require "json"
require "minitest/autorun"
require_relative "gen/examples/raft"

class RaftTest < Minitest::Test
  R = Examples::Raft
  RUNS = JSON.parse(File.read(File.join(__dir__, "../vectors/raft.json")))
  INPUTS = %w[size timeoutPct heartbeatPct clientPct crashPct partitionPct dropPct dupPct seed steps].freeze

  def config_of(r)
    R::Config.new(size: Integer(r["size"]), timeout_pct: Integer(r["timeoutPct"]),
                  heartbeat_pct: Integer(r["heartbeatPct"]), client_pct: Integer(r["clientPct"]),
                  crash_pct: Integer(r["crashPct"]), partition_pct: Integer(r["partitionPct"]),
                  drop_pct: Integer(r["dropPct"]), dup_pct: Integer(r["dupPct"]))
  end

  def summary(c)
    {
      "leaders" => R.cluster_leaders(c).map { |t, l| [t.to_s, l.to_s] },
      "terms" => c.nodes.map { |n| n.current_term.to_s },
      "committed" => c.nodes.map { |n| R.node_committed(n).map { |e| "#{e.term}:#{e.cmd}" } },
      "logSizes" => c.nodes.map { |n| n.log.length.to_s },
      "delivered" => c.delivered.to_s, "dropped" => c.dropped.to_s,
      "duplicated" => c.duplicated.to_s, "crashes" => c.crashes.to_s,
      "partitions" => c.partitions.to_s, "requests" => c.requests.to_s,
      "inflight" => c.inflight.length.to_s, "finalSeed" => c.seed.to_s,
      "electionSafety" => R.cluster_election_safety(c), "logMatching" => R.cluster_log_matching(c),
      "stateMachineSafety" => R.cluster_state_machine_safety(c),
      "leaderCompleteness" => R.cluster_leader_completeness(c)
    }
  end

  def test_generated_raft_reproduces_every_lean_run_exactly
    assert_equal 180, RUNS.length
    RUNS.each do |r|
      c = R.simulate(config_of(r), Integer(r["seed"]), Integer(r["steps"]))
      assert_equal r.except(*INPUTS), summary(c), "size #{r['size']} seed #{r['seed']} steps #{r['steps']}"
    end
  end

  def test_runs_elect_leaders_commit_entries_and_stay_safe_on_more_seeds
    cfg = R::Config.new(size: 5, timeout_pct: 3, heartbeat_pct: 8, client_pct: 5, crash_pct: 1,
                        partition_pct: 1, drop_pct: 10, dup_pct: 5)
    committed = 0
    200.times do |seed|
      c = R.simulate(cfg, seed, 800)
      s = summary(c)
      assert s["electionSafety"] && s["logMatching"] && s["stateMachineSafety"] && s["leaderCompleteness"],
             "seed #{seed}"
      refute_empty s["leaders"], "seed #{seed}: no leader"
      committed += 1 unless c.committed.empty?
    end
    assert_operator committed, :>=, 190, "only #{committed} of 200 runs committed entries"
  end
end
