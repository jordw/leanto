# Fixtures/Cases.lean, replayed by name (port of tests/ts/cases.test.ts):
# `run(which, arg)` must give Lean's result for every case in
# tests/vectors/cases.json.
require "json"
require "minitest/autorun"
require_relative "gen/fixtures/cases"

class CasesTest < Minitest::Test
  V = JSON.parse(File.read(File.join(__dir__, "../vectors/cases.json")))

  def test_named_cases_reproduce_lean
    V.each do |c|
      assert_equal c["result"], Fixtures::Cases.run(c["which"], c["arg"]), "#{c["which"]}(#{c["arg"].inspect})"
    end
  end
end
