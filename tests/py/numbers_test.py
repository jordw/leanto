"""Int and fixed-width integers (Fixtures/Numbers.lean; port of
tests/ts/numbers.test.ts). Expected values are Lean's:
`#eval (-7 : Int) / 2 = -4`, `(-7 : Int) % 2 = 1`, and so on."""

from gen.fixtures import numbers as N


def test_int_div_and_mod_are_euclidean_and_zero_safe() -> None:
    assert N.div_mod(7, 2) == (3, 1)
    assert N.div_mod(-7, 2) == (-4, 1)
    assert N.div_mod(7, -2) == (-3, 1)
    assert N.div_mod(-7, -2) == (4, 1)
    assert N.div_mod(-6, 3) == (-2, 0)
    assert N.div_mod(5, 0) == (0, 5)
    assert N.div_mod(-5, 0) == (0, -5)


def test_int_arithmetic_and_conversions() -> None:
    assert N.int_ops(3, 4) == -3 + 8 - (3 - 4)
    assert N.clamp_to_nat(-3) == 0
    assert N.clamp_to_nat(3) == 3
    assert N.abs_diff(3, 10) == 7
    assert N.is_neg(-1) is True
    assert N.is_neg(0) is False
    assert [N.sign(-5), N.sign(0), N.sign(9)] == [-1, 0, 1]


def test_uint_n_wraps_modulo_2_to_the_n() -> None:
    assert N.wrap64(2**63, 2) == 1
    assert N.wrap64(2**64 - 1, 1) == 0
    assert N.wrap8(3, 5) == 254
    assert N.mix(0xFFFFFFFF) == ((0xFFFFFFFF << 5) % 2**32) ^ ((0xFFFFFFFF >> 3) & 0xFFFF)
    assert N.u8_to_nat(255) == 256
    assert N.nat_to_u16(70_000) == 70_000 % 65_536
    assert N.udiv(7, 0) == (0, 7)
