# frozen_string_literal: true

# Money formatting and parsing (Examples/Money.lean; port of
# tests/ts/money.test.ts), against tests/vectors/money.json.
require "json"
require "minitest/autorun"
require_relative "gen/examples/money"

class MoneyTest < Minitest::Test
  M = Examples::Money
  V = JSON.parse(File.read(File.join(__dir__, "../vectors/money.json")))

  def str(x) = x&.to_s

  def test_format_and_parse_reproduce_every_lean_amount
    assert_equal 346, V["format"].length
    V["format"].each do |c|
      s = M.format_(Integer(c["cents"]))
      actual = { "format" => s, "parse" => str(M.parse(s)), "parsePlain" => str(M.parse(c["plain"])) }
      assert_equal c.slice(*actual.keys), actual, c["cents"]
    end
  end

  def test_parse_accepts_and_rejects_as_lean_does
    assert_equal 63, V["parse"].length
    V["parse"].each do |c|
      if c["parse"].nil?
        assert_nil M.parse(c["input"]), c["input"].inspect
      else
        assert_equal c["parse"], str(M.parse(c["input"])), c["input"].inspect
      end
    end
  end
end
