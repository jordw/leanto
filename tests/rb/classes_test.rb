# frozen_string_literal: true

# Type classes (Fixtures/Classes.lean; port of tests/ts/classes.test.ts):
# host code passes a dictionary of its own to a generic function. The
# functions' results on Lean values are Lean's, replayed in every language
# (Fixtures/Replay/Classes.lean).
require "minitest/autorun"
require_relative "gen/fixtures/classes"

class ClassesTest < Minitest::Test
  C = Fixtures::Classes

  def test_host_code_passes_the_beq_dictionary_itself
    assert_equal 2, C.count_eq(Fixtures::LeanLib::BEq.new(beq: ->(a, b) { a == b }), "x", %w[x y x])
  end
end
