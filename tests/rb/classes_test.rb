# frozen_string_literal: true

# Type classes (Fixtures/Classes.lean; port of tests/ts/classes.test.ts):
# dictionaries for user instances and generic functions, native code for
# builtin instances.
require "minitest/autorun"
require_relative "gen/fixtures/classes"

class ClassesTest < Minitest::Test
  C = Fixtures::Classes

  def test_derived_beq_on_a_structure
    assert_equal true, C.same_amount(C::Money.new(cents: 5), C::Money.new(cents: 5))
    assert_equal false, C.same_amount(C::Money.new(cents: 5), C::Money.new(cents: 6))
  end

  def test_generic_function_with_a_beq_dictionary
    ms = [1, 2, 1].map { |c| C::Money.new(cents: c) }
    assert_equal 2, C.count_money(C::Money.new(cents: 1), ms)
    assert_equal 2, C.count_nat(3, [3, 3, 4])
    # callers from Ruby pass the dictionary themselves
    assert_equal 2, C.count_eq(Fixtures::LeanLib::BEq.new(beq: ->(a, b) { a == b }), "x", %w[x y x])
  end

  def test_builtin_instances_map_to_native_code
    assert_equal 6, C.total([1, 2, 3])
    assert_equal 0, C.total([])
    assert_equal [6, [0, 2, 4]], C.totals([1, 2])
    assert_equal true, C.has_sku(%w[a b], "b")
    assert_equal false, C.has_sku(%w[a b], "c")
    assert_equal 7, C.larger(3, 7)
    assert_equal %i[lt eq gt], [C.order(1, 2), C.order(2, 2), C.order(3, 2)]
  end
end
