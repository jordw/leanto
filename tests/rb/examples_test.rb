# frozen_string_literal: true

# Behaviour of the generated Ruby for Examples/ (port of tests/ts/examples.test.ts,
# same expected values: Lean's semantics).
require "minitest/autorun"
require_relative "gen/examples/billing"
require_relative "gen/fixtures/spike"

class ExamplesTest < Minitest::Test
  B = Examples::Billing
  S = Fixtures::Spike

  def test_subtotal_sums_unit_price_times_quantity
    items = [B::LineItem.new(sku: "a", unit_cents: 250, qty: 2), B::LineItem.new(sku: "b", unit_cents: 99, qty: 3)]
    assert_equal 797, B.subtotal(items)
    assert_equal 0, B.subtotal([])
    # arbitrary precision: values beyond 2^64
    assert_equal 3 * 2**70, B.subtotal([B::LineItem.new(sku: "x", unit_cents: 2**70, qty: 3)])
  end

  def test_tier_pct_matches_each_enum_constructor
    assert_equal [0, 5, 15], %i[basic silver gold].map { |t| B.tier_pct(t) }
    assert_equal %i[basic silver gold], B::Tier
  end

  def test_nat_subtraction_truncates_at_zero
    assert_equal 0, S.pos_nat_pred(S::PosNat.new(val: 1))
    # stdOps: s.length + (n - 3) + xs.length, a.push n
    assert_equal [3, [1, 1]], S.std_ops("ab", 1, [7], [1])
  end

  def test_string_length_counts_code_points
    assert_equal [2, [3]], S.std_ops("👍é", 3, [], [])
  end

  def test_tagged_unions
    assert_equal 12, S.area(S::Shape::Circle.new(r: 2))
    assert_equal 12, S.area(S::Shape::Rect.new(w: 3, h: 4))
    assert_equal 0, S.area(S::Shape::Empty.new)
  end

  def test_polymorphic_functions_and_structures
    assert_equal "d", S.first_or([], "d")
    assert_equal "x", S.first_or(%w[x y], "d")
    assert_equal S::Pair.new(fst: 2, snd: 1), S.swap(S::Pair.new(fst: 1, snd: 2))
    assert_equal "only", S.safe_head(["only"])
  end

  def test_self_tail_recursion_over_a_list_runs_as_a_loop_in_linear_time
    # 10^6 elements: a loop that copied the tail each step would never finish
    xs = (0...1_000_000).to_a
    assert_equal 999_999 * 1_000_000 / 2, S.sum_acc(xs, 0)
    assert_equal [30, 4], S.drop_small([1, 2, 30, 4])
    assert_equal [], S.drop_small([1, 2])
  end

  def test_a_lambda_capturing_a_parameter_sees_the_value_of_its_own_iteration
    # adders [1, 2] 10 [] = [fun y => y + 2 + 11, fun y => y + 1 + 10]
    assert_equal [13, 11], S.adders([1, 2], 10, []).map { |f| f.(0) }
  end

  def test_join_points_and_user_calls
    assert_equal "big!", S.classify(11, "!")
    assert_equal "small!", S.classify(10, "!")
    # z = x + 1 = 3; z*z + z*x + y*z + x*y*z = 9 + 6 + 15 + 30
    assert_equal 60, S.join_pt(true, 2, 5)
    assert_equal 12, S.quad(3)
  end
end
