# frozen_string_literal: true

# What host code sees of the generated Ruby for Examples/. Results of
# Examples.Cart and Fixtures.Spike are Lean's, replayed in every language
# (Fixtures/Replay/Cart.lean, Fixtures/Replay/Spike.lean).
require "minitest/autorun"
require_relative "gen/examples/cart"

class ExamplesTest < Minitest::Test
  B = Examples::Cart

  def test_tier_lists_its_constructors
    assert_equal %i[basic silver gold], B::Tier
  end
end
