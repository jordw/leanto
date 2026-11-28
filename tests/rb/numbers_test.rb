# frozen_string_literal: true

# Int and fixed-width integers (Examples/Numbers.lean; port of
# tests/ts/numbers.test.ts). Expected values are Lean's:
# `#eval (-7 : Int) / 2 = -4`, `(-7 : Int) % 2 = 1`, and so on.
require "minitest/autorun"
require_relative "gen/examples/numbers"

class NumbersTest < Minitest::Test
  N = Examples::Numbers

  def test_int_div_and_mod_are_euclidean_and_zero_safe
    assert_equal [3, 1], N.div_mod(7, 2)
    assert_equal [-4, 1], N.div_mod(-7, 2)
    assert_equal [-3, 1], N.div_mod(7, -2)
    assert_equal [4, 1], N.div_mod(-7, -2)
    assert_equal [-2, 0], N.div_mod(-6, 3)
    assert_equal [0, 5], N.div_mod(5, 0)
    assert_equal [0, -5], N.div_mod(-5, 0)
  end

  def test_int_arithmetic_and_conversions
    assert_equal(-3 + 8 - (3 - 4), N.int_ops(3, 4))
    assert_equal 0, N.clamp_to_nat(-3)
    assert_equal 3, N.clamp_to_nat(3)
    assert_equal 7, N.abs_diff(3, 10)
    assert_equal true, N.is_neg(-1)
    assert_equal false, N.is_neg(0)
    assert_equal [-1, 0, 1], [N.sign(-5), N.sign(0), N.sign(9)]
  end

  def test_uint_n_wraps_modulo_2_to_the_n
    assert_equal 1, N.wrap64(2**63, 2)
    assert_equal 0, N.wrap64(2**64 - 1, 1)
    assert_equal 254, N.wrap8(3, 5)
    assert_equal ((0xFFFFFFFF << 5) % 2**32) ^ ((0xFFFFFFFF >> 3) & 0xFFFF), N.mix(0xFFFFFFFF)
    assert_equal 256, N.u8_to_nat(255)
    assert_equal 70_000 % 65_536, N.nat_to_u16(70_000)
    assert_equal [0, 7], N.udiv(7, 0)
  end
end
