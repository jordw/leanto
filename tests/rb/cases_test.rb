# Fixtures/Cases.lean, replayed by name (port of tests/ts/cases.test.ts):
# `run(which, arg)` must give Lean's result for every case in
# tests/vectors/cases.json, except the recursions deeper than Ruby's VM
# stack, which raise `Leanto::Rt::RecursionTooDeepError` naming the entry
# point `run` (docs/limitations.md, "Recursion depth").
# TOO_DEEP lists the cases that may: the recursions (other than
# self tail calls) 20,000 or more levels deep. Each of them gives Lean's result
# or that error; the deepest, 1,000,001 levels of mutual recursion, always
# raises it. No other case may raise it.
require "json"
require "minitest/autorun"
require_relative "gen/fixtures/cases"

class CasesTest < Minitest::Test
  V = JSON.parse(File.read(File.join(__dir__, "../vectors/cases.json")))

  TOO_DEEP = [
    "deep.sumList(20000)",
    "deep.doubleAll(20000)",
    "deep.maxList(20000)",
    "deep.alternate(20000)",
    "deep.evens(20000)",
    "deep.addDigits(20000)",
    "deep.triangle(20000)",
    "deep.isort(20000)",
    "deep.joinWith(20000)",
    "rec.left(100000)",
    "rec.right(100000)",
    "rec.zigzag(100000)",
    "rec.sumTo(100000)",
    "rec.leftSum(100000)",
    "rec.cmds(100000)",
    "rec.evenSum(100000)",
    "rec.evenOdd(1000000)",
    "rec.evenOdd(1000001)",
    "trees.even(50000)",
    "trees.chain(100000)"
  ].freeze

  def test_named_cases_reproduce_lean
    deep = []
    V.each do |c|
      key = "#{c["which"]}(#{c["arg"]})"
      begin
        got = Fixtures::Cases.run(c["which"], c["arg"])
      rescue Leanto::Rt::RecursionTooDeepError => e
        assert_equal "run", e.fn, key
        assert e.message.start_with?("leanto: recursion too deep in run (stack limit of Ruby"), e.message
        deep << key
        next
      end
      assert_equal c["result"], got, key
    end
    assert_equal [], deep - TOO_DEEP, "raised RecursionTooDeepError"
    assert_includes deep, "rec.evenOdd(1000001)", "1,000,001 levels raise RecursionTooDeepError"
  end
end
