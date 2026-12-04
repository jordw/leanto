# frozen_string_literal: true

# Host code may keep the values it passes to generated functions: those are
# never updated in place (Leanto/Own.lean, "The boundary with host code";
# port of tests/ts/ownership.test.ts). Each call must leave the host's value
# as it was, so two calls on one value give one result.
require "minitest/autorun"
require_relative "gen/fixtures/aliasing"

class OwnershipTest < Minitest::Test
  A = Fixtures::Aliasing

  def input = A::Hold.new(log: [1], tags: ["t"], n: 0)

  def test_values_the_host_passes_are_not_updated_in_place
    h = input
    a = A.hold_run(h, 3)
    b = A.hold_run(h, 3)
    assert_equal input, h
    assert_equal b, a
    c = A.hold_step(a, 9)
    assert_equal b, a
    assert_equal c, A.hold_step(a, 9)
    assert_equal A.hold_step(input, 9), A.hold_step(h, 9)
    assert_equal input, h
  end
end
