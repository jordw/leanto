# frozen_string_literal: true

# Fixtures.ArrayFind (Array.find?, findSome?, findRev?, findSomeRev?, once
# rejected as "types as values"): summary(s, k) for every case of
# tests/vectors/arrayfind.json, computed by Lean with the library functions
# (tests/vectors/ArrayFind.lean), must equal Lean's result.
require "json"
require "minitest/autorun"
require_relative "gen/fixtures/array_find"

class ArrayFindTest < Minitest::Test
  def test_array_searches_agree_with_lean
    cases = JSON.parse(File.read(File.join(__dir__, "../vectors/arrayfind.json")))
    cases.each do |c|
      assert_equal c["result"], Fixtures::ArrayFind.summary(c["s"], Integer(c["k"], 10)), "#{c["s"]} #{c["k"]}"
    end
  end
end
