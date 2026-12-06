# frozen_string_literal: true

# Fixtures.Nat53Keys: maps and sets keyed by Nat53 and Int53 (the ids,
# counts and times docs/guide.md recommends them for). summary(s, k) for
# every case of tests/vectors/nat53keys.json (Lean's results,
# tests/vectors/Nat53Keys.lean) must equal Lean's.
require "json"
require "minitest/autorun"
require_relative "gen/fixtures/nat53_keys"

class Nat53KeysTest < Minitest::Test
  def test_maps_keyed_by_nat53_agree_with_lean
    v = JSON.parse(File.read(File.join(__dir__, "../vectors/nat53keys.json")))
    v["cases"].each do |c|
      assert_equal c["result"], Fixtures::Nat53Keys.summary(c["s"], Integer(c["k"], 10)), "#{c["s"]} #{c["k"]}"
    end
  end
end
