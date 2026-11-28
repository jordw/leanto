# frozen_string_literal: true

# Observed-remove set (Examples/ORSet.lean; port of tests/ts/orset.test.ts):
# replicas, their operations and merges are generated from Lean. Every run
# must end with the replica states Lean computed (tests/vectors/orset.json,
# from tests/vectors/ORSet.lean).
require "json"
require "minitest/autorun"
require_relative "gen/examples/or_set"

class ORSetTest < Minitest::Test
  O = Examples::ORSet
  RUNS = JSON.parse(File.read(File.join(__dir__, "../vectors/orset.json")))
  ELEMS = ["a", "b", "c", "d", "", "é", "𝄞"].freeze

  def op(o)
    case o["op"]
    when "add" then O::Op::Add.new(replica: Integer(o["replica"]), elem: o["elem"])
    when "remove" then O::Op::Remove.new(replica: Integer(o["replica"]), elem: o["elem"])
    else O::Op::Merge.new(dst: Integer(o["dst"]), src: Integer(o["src"]))
    end
  end

  def test_generated_or_set_reproduces_every_lean_run
    assert_equal 120, RUNS.length
    RUNS.each_with_index do |r, k|
      rs = O.run(Integer(r["n"]), r["ops"].map { op(_1) })
      actual = rs.map do |x|
        { "elements" => O.state_elements(x.state).keys.sort, "clock" => x.clock.to_s,
          "adds" => x.state.adds.size.to_s, "removed" => x.state.removed.size.to_s }
      end
      expected = r["replicas"].map { |x| x.merge("elements" => x["elements"].sort) }
      assert_equal expected, actual, "run #{k}"
      rs.each_with_index do |x, i|
        ELEMS.each do |e|
          assert_equal r["replicas"][i]["elements"].include?(e), O.state_contains(x.state, e), "run #{k} replica #{i} #{e}"
        end
      end
    end
  end
end
