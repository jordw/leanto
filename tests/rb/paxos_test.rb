# frozen_string_literal: true

# Single-decree Paxos (Examples/Paxos.lean; port of tests/ts/paxos.test.ts):
# the protocol and its simulated cluster are generated from Lean. Every run
# must match Lean's own run of the same seed exactly (tests/vectors/paxos.json,
# from tests/vectors/Paxos.lean).
require "json"
require "minitest/autorun"
require_relative "gen/examples/paxos"

class PaxosTest < Minitest::Test
  P = Examples::Paxos
  RUNS = JSON.parse(File.read(File.join(__dir__, "../vectors/paxos.json")))

  def test_generated_paxos_reproduces_every_lean_run_exactly
    assert_equal 240, RUNS.length
    RUNS.each do |r|
      cfg = P::Config.new(size: Integer(r["size"]), drop_pct: Integer(r["dropPct"]),
                          timeout_pct: Integer(r["timeoutPct"]))
      c = P.simulate(cfg, Integer(r["seed"]), Integer(r["steps"]))
      actual = {
        "chosen" => P.cluster_chosen(c), "agrees" => P.cluster_agrees(c),
        "delivered" => c.delivered.to_s, "dropped" => c.dropped.to_s,
        "inflight" => c.inflight.length.to_s, "finalSeed" => c.seed.to_s,
        "ballots" => c.nodes.map { |n| n.ballot.round.to_s }
      }
      expected = r.slice(*actual.keys)
      assert_equal expected, actual, "size #{r['size']} seed #{r['seed']} steps #{r['steps']}"
    end
  end

  def test_agreement_holds_on_many_more_seeds_than_the_vectors_cover
    cfg = P::Config.new(size: 5, drop_pct: 20, timeout_pct: 5)
    500.times do |seed|
      c = P.simulate(cfg, seed, 600)
      assert P.cluster_agrees(c), "seed #{seed}: #{P.cluster_chosen(c).inspect}"
    end
  end
end
