# frozen_string_literal: true

# What host code sees of the generated Ruby for Examples/ and
# Fixtures/Spike.lean. Results are Lean's, replayed in every language
# (Fixtures/Replay/Cart.lean, Fixtures/Replay/Spike.lean); this file checks
# only what a replayed case cannot.
require "minitest/autorun"
require_relative "gen/examples/cart"
require_relative "gen/fixtures/spike"

class ExamplesTest < Minitest::Test
  B = Examples::Cart
  S = Fixtures::Spike

  def test_tier_lists_its_constructors
    assert_equal %i[basic silver gold], B::Tier
  end

  def test_self_tail_recursion_over_a_host_built_list_runs_as_a_loop
    # 10^6 elements: a loop that copied the tail each step would never finish,
    # and recursion would exhaust the stack
    xs = (0...1_000_000).to_a
    S.sum_acc(xs, 0)
    S.last_or(0, xs)
  end
end
