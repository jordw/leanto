# Conformance: every seeded simulation in vectors/billing.json, computed by
# Lean, must come out the same from the generated Ruby (gen/rb).
require "json"
require "minitest/autorun"
require_relative "../gen/rb/billing/sim"

class BillingConformanceTest < Minitest::Test
  VECTORS = JSON.parse(File.read(File.join(__dir__, "../vectors/billing.json")))

  def test_simulated_runs_match_lean
    VECTORS.each do |v|
      got = Billing::Sim.run_summary(Billing::Sim.simulate(Integer(v["seed"]), Integer(v["failPct"]), Integer(v["steps"])))
      assert_equal v["summary"], got, "seed #{v["seed"]}, #{v["steps"]} steps"
    end
  end
end
