# frozen_string_literal: true

# Fixtures.Batch14 (v0.4 plan item 14: HashMap.alter/modify, lambdas in an
# array literal and returning lambdas, recursion through Option.map, fun (k, _),
# subscripted locals, a field named out, a constructor named like its type):
# summary(s, k) for every case of tests/vectors/batch14.json (Lean's results,
# tests/vectors/Batch14.lean) must equal Lean's.
require "json"
require "minitest/autorun"
require_relative "gen/fixtures/batch14"

class Batch14Test < Minitest::Test
  def test_batch14_agrees_with_lean
    cases = JSON.parse(File.read(File.join(__dir__, "../vectors/batch14.json")))["cases"]
    cases.each do |c|
      assert_equal c["result"], Fixtures::Batch14.summary(c["s"], Integer(c["k"], 10)), "#{c["s"]} #{c["k"]}"
    end
  end
end
