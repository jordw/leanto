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

  # Whole-number money ops (Examples/Money.lean): convert at a rate, apply a percentage, split, add and sum a ledger
  # (against tests/vectors/money.json).
  def test_money_ops
    assert_equal 240, V["convert"].length
    V["convert"].each { assert_equal _1["convert"], M.convert_cents(Integer(_1["a"]), Integer(_1["b"])).to_s, _1.inspect }
    assert_equal 240, V["percent"].length
    V["percent"].each { assert_equal _1["percent"], M.percent_of(Integer(_1["a"]), Integer(_1["b"])).to_s, _1.inspect }
    assert_equal 140, V["split"].length
    V["split"].each do |c|
      assert_equal c["split"], M.split_charge(Integer(c["amount"]), Integer(c["n"])).to_s
      assert_equal c["remainder"], M.charge_remainder(Integer(c["amount"]), Integer(c["n"])).to_s
    end
    assert_equal 60, V["add"].length
    V["add"].each { assert_equal _1["sum"], M.cents_add(Integer(_1["a"]), Integer(_1["b"])).to_s, _1["a"] }
    assert_equal 4, V["ledger"].length
    V["ledger"].each { assert_equal _1["balance"], M.ledger_balance(_1["charges"].map { |s| Integer(s) }).to_s, _1["charges"].inspect }
  end
end
