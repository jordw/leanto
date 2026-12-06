# frozen_string_literal: true

# Fixtures.NestedFold: lists built by `::` in folds and loops nested in one
# another (Leanto/InPlace.lean). check_at(w, n) for every case of
# tests/vectors/nestedfold.json (Lean's results,
# tests/vectors/NestedFold.lean) must equal Lean's; `bin/test --perf`
# times perf.revFlat, perf.revFlatLoop and perf.runEffects.
require "json"
require "minitest/autorun"
require_relative "gen/fixtures/nested_fold"

class NestedFoldTest < Minitest::Test
  def test_nested_folds_agree_with_lean
    v = JSON.parse(File.read(File.join(__dir__, "../vectors/nestedfold.json")))
    refute_empty v["cases"]
    v["cases"].each do |c|
      assert_equal c["result"], Fixtures::NestedFold.check_at(c["w"], Integer(c["n"], 10)), "#{c["w"]} #{c["n"]}"
    end
  end
end
