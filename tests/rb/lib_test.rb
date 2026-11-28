# frozen_string_literal: true

# Library coverage (Fixtures/Lib.lean; port of tests/ts/lib.test.ts): native
# mappings and library functions translated from their Lean definitions.
require "minitest/autorun"
require_relative "gen/fixtures/lib"
require_relative "gen/fixtures/spike"

class LibTest < Minitest::Test
  L = Fixtures::Lib
  S = Fixtures::Spike

  ORDERS = [
    L::Order.new(id: "a", cents: 100, paid: true),
    L::Order.new(id: "b", cents: 250, paid: false),
    L::Order.new(id: "c", cents: 40, paid: false)
  ].freeze

  def test_filter_fold_all_is_empty
    assert_equal 290, L.unpaid_total(ORDERS)
    assert_equal false, L.all_paid(ORDERS)
    assert_equal false, L.all_paid([])
    assert_equal true, L.all_paid([ORDERS[0]])
  end

  def test_find_head_option_map_get_d
    assert_equal 250, L.cents_of(ORDERS, "b")
    assert_equal 0, L.cents_of(ORDERS, "zz")
    assert_equal "a", L.first_id(ORDERS)
    assert_equal "none", L.first_id([])
  end

  def test_get_last_option_bind_zip_with_partition_to_string
    assert_nil L.last_cents(ORDERS)
    assert_equal 100, L.last_cents([ORDERS[0]])
    assert_nil L.last_cents([])
    assert_equal [11, 22], L.pair_sums([1, 2, 3], [10, 20])
    assert_equal [[ORDERS[0]], [ORDERS[1], ORDERS[2]]], L.split(ORDERS)
    assert_equal "#42", L.label(42)
  end

  def test_cursor_offsets_a_tail_of_a_tail
    assert_equal 14, S.pair_products([1, 2, 3, 4, 5], 0)
    assert_equal 9, S.last_or(9, [])
    assert_equal 3, S.last_or(9, [1, 2, 3])
    assert_equal 999_999, S.last_or(0, (0...1_000_000).to_a)
  end

  def test_partial_application_and_functions_returning_functions
    assert_equal [2, 4], L.doubled([1, 2])
    assert_equal [2, 3], L.add_one_to([1, 2])
    assert_equal 3, L.three
  end
end
