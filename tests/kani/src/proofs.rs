//! Kani harnesses for the runtime's Nat53/Int53 islands (runtime/rs/rt.rs,
//! "Leanto.Nat53" / "Leanto.Int53", Leanto/Bounded.lean; docs/limitations.md).
//!
//! Every spec is Lean's meaning of the operation, written from its definition,
//! not from the implementation:
//! - `Nat` `+`, `*`: exact; `-` truncates at zero; `a / 0 = 0`, `a % 0 = a`.
//! - `Int` `+`, `-`, `*`, `-x`: exact; `/` and `%` are Lean's Euclidean
//!   `Int.ediv`/`Int.emod`: for b ≠ 0 the quotient q and remainder r are the
//!   unique pair with a = b·q + r and 0 ≤ r < |b|; `a / 0 = 0`, `a % 0 = a`.
//! - `Nat53`/`Int53` operations saturate their exact result at the bound
//!   (`Nat53.ofNat`, `Int53.ofInt`): 2^53 − 1 in magnitude.
//!
//! A harness that needs a quotient states it as a witness: it constrains
//! (q, r) by the Euclidean characterisation above and asserts the operation
//! returns q (or r). Those constraints determine q and r, so the witness is
//! not a free choice. The witness arithmetic is `checked_*`: an overflow is
//! not a solution, so the harness cannot pass or fail on an artefact.
//!
//! Two families. `in_range`: inputs within the type (|x| ≤ 2^53 − 1, the
//! type's invariant, the only assumption). `any_input`: every u64/i64, since
//! the runtime documents that its islands compute Lean's definition on the
//! values as given and saturate the result (rt.rs, the comment above `MAX53`).

use crate::rt::*;

/// 2^53 − 1 as i128, the spec's bound.
const M: i128 = MAX53 as i128;

/// `Int53.ofInt`: an exact integer, saturated to ±(2^53 − 1).
fn clamp53(x: i128) -> i64 {
    if x > M {
        MAX53 as i64
    } else if x < -M {
        -(MAX53 as i64)
    } else {
        x as i64
    }
}

/// `Nat53.ofNat`: an exact natural, capped at 2^53 − 1.
fn cap53(x: u128) -> u64 {
    if x > MAX53 as u128 { MAX53 } else { x as u64 }
}

/// The type's invariant for an `Int53`: |x| ≤ 2^53 − 1 (computed in i128, so
/// i64::MIN is out of range without an overflow).
fn in53(x: i64) -> bool {
    (x as i128).abs() <= M
}

/// The Euclidean characterisation: for b ≠ 0, a = b·q + r and 0 ≤ r < |b|.
/// Overflow is `false`, not a wrap: no witness is accepted by wrapping.
fn is_euclid(a: i128, b: i128, q: i128, r: i128) -> bool {
    match b.checked_mul(q).and_then(|bq| bq.checked_add(r)) {
        Some(v) => v == a && 0 <= r && r < b.abs(),
        None => false,
    }
}

/// The same for naturals: a = b·q + r and r < b (b ≠ 0).
fn is_nat_euclid(a: u128, b: u128, q: u128, r: u128) -> bool {
    match b.checked_mul(q).and_then(|bq| bq.checked_add(r)) {
        Some(v) => v == a && r < b,
        None => false,
    }
}

#[kani::proof]
fn max53_is_two_to_the_53_minus_1() {
    assert_eq!(MAX53, (1u64 << 53) - 1);
}

mod in_range {
    use super::*;

    #[kani::proof]
    fn nat53_add() {
        let a: u64 = kani::any();
        let b: u64 = kani::any();
        kani::assume(a <= MAX53 && b <= MAX53);
        assert_eq!(add_n53(a, b), cap53(a as u128 + b as u128));
    }

    #[kani::proof]
    fn nat53_sub() {
        let a: u64 = kani::any();
        let b: u64 = kani::any();
        kani::assume(a <= MAX53 && b <= MAX53);
        let expect = if a >= b { a - b } else { 0 };
        assert_eq!(sub_n53(a, b), expect);
    }

    #[kani::proof]
    fn nat53_mul() {
        let a: u64 = kani::any();
        let b: u64 = kani::any();
        kani::assume(a <= MAX53 && b <= MAX53);
        assert_eq!(mul_n53(a, b), cap53(a as u128 * b as u128));
    }

    #[kani::proof]
    fn nat53_div() {
        let a: u64 = kani::any();
        let b: u64 = kani::any();
        kani::assume(a <= MAX53 && b <= MAX53);
        if b == 0 {
            assert_eq!(div_n53(a, b), 0);
            return;
        }
        let q: u128 = kani::any();
        let r: u128 = kani::any();
        kani::assume(is_nat_euclid(a as u128, b as u128, q, r));
        assert_eq!(div_n53(a, b) as u128, q);
    }

    #[kani::proof]
    fn nat53_mod() {
        let a: u64 = kani::any();
        let b: u64 = kani::any();
        kani::assume(a <= MAX53 && b <= MAX53);
        if b == 0 {
            assert_eq!(mod_n53(a, b), a);
            return;
        }
        let q: u128 = kani::any();
        let r: u128 = kani::any();
        kani::assume(is_nat_euclid(a as u128, b as u128, q, r));
        assert_eq!(mod_n53(a, b) as u128, r);
    }

    /// a = b·(a / b) + a % b for b ≠ 0 (Lean's `Int.emod_add_ediv`), and for
    /// Nat (`Nat.mod_add_div`).
    #[kani::proof]
    fn nat53_divmod_identity() {
        let a: u64 = kani::any();
        let b: u64 = kani::any();
        kani::assume(a <= MAX53 && b <= MAX53 && b != 0);
        let q = div_n53(a, b) as u128;
        let r = mod_n53(a, b) as u128;
        assert_eq!(a as u128, b as u128 * q + r);
    }

    #[kani::proof]
    fn int53_add() {
        let a: i64 = kani::any();
        let b: i64 = kani::any();
        kani::assume(in53(a) && in53(b));
        assert_eq!(add_i53(a, b), clamp53(a as i128 + b as i128));
    }

    #[kani::proof]
    fn int53_sub() {
        let a: i64 = kani::any();
        let b: i64 = kani::any();
        kani::assume(in53(a) && in53(b));
        assert_eq!(sub_i53(a, b), clamp53(a as i128 - b as i128));
    }

    #[kani::proof]
    fn int53_mul() {
        let a: i64 = kani::any();
        let b: i64 = kani::any();
        kani::assume(in53(a) && in53(b));
        assert_eq!(mul_i53(a, b), clamp53(a as i128 * b as i128));
    }

    #[kani::proof]
    fn int53_neg() {
        let a: i64 = kani::any();
        kani::assume(in53(a));
        assert_eq!(neg_i53(a), clamp53(-(a as i128)));
    }

    #[kani::proof]
    fn int53_div() {
        let a: i64 = kani::any();
        let b: i64 = kani::any();
        kani::assume(in53(a) && in53(b));
        if b == 0 {
            assert_eq!(div_i53(a, b), 0);
            return;
        }
        let q: i128 = kani::any();
        let r: i128 = kani::any();
        kani::assume(is_euclid(a as i128, b as i128, q, r));
        assert_eq!(div_i53(a, b) as i128, clamp53(q) as i128);
    }

    #[kani::proof]
    fn int53_mod() {
        let a: i64 = kani::any();
        let b: i64 = kani::any();
        kani::assume(in53(a) && in53(b));
        if b == 0 {
            assert_eq!(mod_i53(a, b), a);
            return;
        }
        let q: i128 = kani::any();
        let r: i128 = kani::any();
        kani::assume(is_euclid(a as i128, b as i128, q, r));
        assert_eq!(mod_i53(a, b) as i128, clamp53(r) as i128);
    }

    /// a = b·(a / b) + a % b for b ≠ 0 (Lean's `Int.emod_add_ediv`), in range.
    #[kani::proof]
    fn int53_divmod_identity() {
        let a: i64 = kani::any();
        let b: i64 = kani::any();
        kani::assume(in53(a) && in53(b) && b != 0);
        let q = div_i53(a, b) as i128;
        let r = mod_i53(a, b) as i128;
        assert_eq!(a as i128, b as i128 * q + r);
    }

    #[kani::proof]
    fn conv_n53_to_i53() {
        let a: u64 = kani::any();
        kani::assume(a <= MAX53);
        assert_eq!(n53_to_i53(a) as i128, a as i128);
    }

    #[kani::proof]
    fn conv_i53_to_n53() {
        let a: i64 = kani::any();
        kani::assume(in53(a));
        let expect = if a < 0 { 0 } else { a as u64 };
        assert_eq!(i53_to_n53(a), expect);
    }
}

mod any_input {
    use super::*;

    #[kani::proof]
    fn nat53_add() {
        let a: u64 = kani::any();
        let b: u64 = kani::any();
        assert_eq!(add_n53(a, b), cap53(a as u128 + b as u128));
    }

    #[kani::proof]
    fn nat53_sub() {
        let a: u64 = kani::any();
        let b: u64 = kani::any();
        let expect = if a >= b { cap53((a - b) as u128) } else { 0 };
        assert_eq!(sub_n53(a, b), expect);
    }

    #[kani::proof]
    fn nat53_mul() {
        let a: u64 = kani::any();
        let b: u64 = kani::any();
        assert_eq!(mul_n53(a, b), cap53(a as u128 * b as u128));
    }

    #[kani::proof]
    fn nat53_div() {
        let a: u64 = kani::any();
        let b: u64 = kani::any();
        if b == 0 {
            assert_eq!(div_n53(a, b), 0);
            return;
        }
        let q: u128 = kani::any();
        let r: u128 = kani::any();
        kani::assume(is_nat_euclid(a as u128, b as u128, q, r));
        assert_eq!(div_n53(a, b), cap53(q));
    }

    #[kani::proof]
    fn nat53_mod() {
        let a: u64 = kani::any();
        let b: u64 = kani::any();
        if b == 0 {
            assert_eq!(mod_n53(a, b), cap53(a as u128));
            return;
        }
        let q: u128 = kani::any();
        let r: u128 = kani::any();
        kani::assume(is_nat_euclid(a as u128, b as u128, q, r));
        assert_eq!(mod_n53(a, b), cap53(r));
    }

    #[kani::proof]
    fn int53_add() {
        let a: i64 = kani::any();
        let b: i64 = kani::any();
        assert_eq!(add_i53(a, b), clamp53(a as i128 + b as i128));
    }

    #[kani::proof]
    fn int53_sub() {
        let a: i64 = kani::any();
        let b: i64 = kani::any();
        assert_eq!(sub_i53(a, b), clamp53(a as i128 - b as i128));
    }

    #[kani::proof]
    fn int53_mul() {
        let a: i64 = kani::any();
        let b: i64 = kani::any();
        assert_eq!(mul_i53(a, b), clamp53(a as i128 * b as i128));
    }

    #[kani::proof]
    fn int53_neg() {
        let a: i64 = kani::any();
        assert_eq!(neg_i53(a), clamp53(-(a as i128)));
    }

    #[kani::proof]
    fn int53_div() {
        let a: i64 = kani::any();
        let b: i64 = kani::any();
        if b == 0 {
            assert_eq!(div_i53(a, b), 0);
            return;
        }
        let q: i128 = kani::any();
        let r: i128 = kani::any();
        kani::assume(is_euclid(a as i128, b as i128, q, r));
        assert_eq!(div_i53(a, b), clamp53(q));
    }

    #[kani::proof]
    fn int53_mod() {
        let a: i64 = kani::any();
        let b: i64 = kani::any();
        if b == 0 {
            assert_eq!(mod_i53(a, b), clamp53(a as i128));
            return;
        }
        let q: i128 = kani::any();
        let r: i128 = kani::any();
        kani::assume(is_euclid(a as i128, b as i128, q, r));
        assert_eq!(mod_i53(a, b), clamp53(r));
    }

    #[kani::proof]
    fn conv_n53_to_i53() {
        let a: u64 = kani::any();
        assert_eq!(n53_to_i53(a) as i128, cap53(a as u128) as i128);
    }

    #[kani::proof]
    fn conv_i53_to_n53() {
        let a: i64 = kani::any();
        let expect = if a < 0 { 0 } else { cap53(a as u128) };
        assert_eq!(i53_to_n53(a), expect);
    }
}
