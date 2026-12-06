# Replays every suite of Fixtures.Replay (Fixtures/Replay/*.lean): each case
# runs in the generated code and must give the string Lean gave
# (tests/vectors/replay.json, from tests/vectors/Replay.lean).
require "json"
require "minitest/autorun"
require_relative "gen/fixtures/replay/all"

class ReplayTest < Minitest::Test
  ROWS = JSON.parse(File.read(File.join(__dir__, "../vectors/replay.json")))
  SUITES = Fixtures::Replay::All.suites

  def test_the_suites_are_leans
    assert_equal ROWS.map { _1["suite"] }.uniq, SUITES.map(&:name)
  end

  SUITES.each do |suite|
    define_method("test_suite_#{suite.name}") do
      want = ROWS.select { _1["suite"] == suite.name }
      failures = []
      suite.cases.each_with_index do |c, i|
        got = begin
          c.run.(nil)
        rescue StandardError => e
          "raised #{e.class}: #{e.message}"
        end
        w = want[i]
        next if w && w["case"] == c.name && w["result"] == got

        failures << "#{c.name}: got #{got}; Lean: #{w ? "#{w["case"]} = #{w["result"]}" : "no case"}"
      end
      assert_equal [], failures
      assert_equal want.length, suite.cases.length
    end
  end
end
