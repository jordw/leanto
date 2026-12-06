//! Int and fixed-width integers (Fixtures/Numbers.lean; port of
//! tests/ts/numbers.test.ts). Expected values are Lean's:
//! `#eval (-7 : Int) / 2 = -4`, `(-7 : Int) % 2 = 1`, and so on.

use fixtures::fixtures::numbers::{
    abs_diff, clamp_to_nat, div_mod, int_ops, is_neg, mix, nat_to_u16, sign, u8_to_nat, udiv,
    wrap8, wrap64,
};
use fixtures::rt::{Int, Nat};

fn i(n: i64) -> Int {
    Int::from(n)
}

#[test]
fn int_div_and_mod_are_euclidean_and_zero_safe() {
    assert_eq!(div_mod(&i(7), &i(2)), (i(3), i(1)));
    assert_eq!(div_mod(&i(-7), &i(2)), (i(-4), i(1)));
    assert_eq!(div_mod(&i(7), &i(-2)), (i(-3), i(1)));
    assert_eq!(div_mod(&i(-7), &i(-2)), (i(4), i(1)));
    assert_eq!(div_mod(&i(-6), &i(3)), (i(-2), i(0)));
    assert_eq!(div_mod(&i(5), &i(0)), (i(0), i(5)));
    assert_eq!(div_mod(&i(-5), &i(0)), (i(0), i(-5)));
}

#[test]
fn int_arithmetic_and_conversions() {
    assert_eq!(int_ops(&i(3), &i(4)), i(-3 + 8 - (3 - 4)));
    assert_eq!(clamp_to_nat(&i(-3)), Nat::from(0));
    assert_eq!(clamp_to_nat(&i(3)), Nat::from(3));
    assert_eq!(abs_diff(&Nat::from(3), &Nat::from(10)), Nat::from(7));
    assert!(is_neg(&i(-1)));
    assert!(!is_neg(&i(0)));
    assert_eq!([sign(&i(-5)), sign(&i(0)), sign(&i(9))], [i(-1), i(0), i(1)]);
}

#[test]
fn uint_n_wraps_modulo_2_to_the_n() {
    assert_eq!(wrap64(1 << 63, 2), 1);
    assert_eq!(wrap64(u64::MAX, 1), 0);
    assert_eq!(wrap8(3, 5), 254);
    assert_eq!(
        mix(0xFFFF_FFFF),
        (0xFFFF_FFFFu32 << 5) ^ ((0xFFFF_FFFF >> 3) & 0xFFFF)
    );
    assert_eq!(u8_to_nat(255), Nat::from(256));
    assert_eq!(nat_to_u16(Nat::from(70_000)), (70_000 % 65_536) as u16);
    assert_eq!(udiv(7, 0), (0, 7));
}
