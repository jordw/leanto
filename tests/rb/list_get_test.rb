# frozen_string_literal: true

# Fixtures.ListGet (`xs[i]?` on a List, once an O(i)
# loop): summary(s, k) for every case of
# tests/vectors/listget.json, computed by Lean with the library functions
# (tests/vectors/ListGet.lean), must equal Lean's result.
require "json"
require "minitest/autorun"
require_relative "gen/fixtures/list_get"

class ListGetTest < Minitest::Test
  def test_list_lookups_agree_with_lean
    cases = JSON.parse(File.read(File.join(__dir__, "../vectors/listget.json")))
    cases.each do |c|
      assert_equal c["result"], Fixtures::ListGet.summary(c["s"], Integer(c["k"], 10)), "#{c["s"]} #{c["k"]}"
    end
  end
end
