//! leanto runtime for Rust. Copied to `src/rt.rs` by `leanto gen --to rs`, or
//! a dependency, the crate `leanto-runtime` (`leanto gen --to rs --runtime package`).
//!
//! The types generated code is written in, with Lean's semantics (docs/design.md
//! §3.4):
//! - [`Nat`] and [`Int`]: arbitrary precision, stored as a `u64`/`i64` until
//!   a result overflows, then as a shared big integer. `Nat` subtraction
//!   truncates at zero; division by zero is zero and modulo zero is the
//!   dividend; `Int` `/` and `%` are Euclidean.
//! - [`List`] (Lean's `List` and `Array`) and [`Map`] (`Std.HashMap`):
//!   immutable values behind an `Arc`. Clones are cheap; an update copies
//!   only when the value is shared, so a uniquely held list is updated in
//!   place, as Lean does.
//!
//! Generated code passes every value by value (it is moved where Lean would
//! consume it, cloned where Lean would increment a reference count), so
//! functions here take `self` and arguments by value too, except lookups.

use std::collections::{BTreeMap, VecDeque};
use std::fmt;
use std::cell::RefCell;
use std::mem::ManuallyDrop;
use std::ops::Deref;
use std::sync::{Arc, LazyLock};

/// The leanto version this runtime belongs to.
pub const VERSION: &str = "0.6.0";

/// Exists only in this version of the runtime. A crate generated with
/// `--runtime package` depends on the `leanto-runtime` crate and refers to the
/// constant of the leanto version that generated it, so a runtime of another
/// version fails to compile (the runtime's internals change between leanto
/// versions).
pub const VERSION_0_6_0: &str = VERSION;

// `Nat` and `Int` (and what takes or returns them) need the `bigint` feature,
// which `leanto gen` turns on exactly when the generated code uses them: a
// crate over fixed-width integers, strings and collections has no num-* crate.
#[cfg(feature = "bigint")]
use std::cmp::Ordering;
#[cfg(feature = "bigint")]
use std::ops::{Add, BitAnd, BitOr, BitXor, Div, Mul, Neg, Rem, Shl, Shr, Sub};
#[cfg(feature = "bigint")]
use std::str::FromStr;

#[cfg(feature = "bigint")]
use num_bigint::{BigInt, BigUint};
#[cfg(feature = "bigint")]
use num_integer::Integer;
#[cfg(feature = "bigint")]
use num_traits::{One, Signed, ToPrimitive};

// ---------------------------------------------------------------------------
// Nat

#[cfg(feature = "bigint")]
/// Lean's `Nat`: a natural number of any size.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Nat(N);

#[cfg(feature = "bigint")]
/// Invariant: `Big` only holds values above `u64::MAX`.
#[derive(Clone, PartialEq, Eq, Hash)]
enum N {
    Small(u64),
    Big(Arc<BigUint>),
}

#[cfg(feature = "bigint")]
impl Nat {
    pub const ZERO: Nat = Nat(N::Small(0));

    fn of_big(b: BigUint) -> Nat {
        match b.to_u64() {
            Some(n) => Nat(N::Small(n)),
            None => Nat(N::Big(Arc::new(b))),
        }
    }

    fn to_big(&self) -> BigUint {
        match &self.0 {
            N::Small(n) => BigUint::from(*n),
            N::Big(b) => (**b).clone(),
        }
    }

    /// A literal too large for `u64`.
    pub fn lit(digits: &str) -> Nat {
        digits.parse().expect("a decimal literal")
    }

    pub fn from_usize(n: usize) -> Nat {
        Nat(N::Small(n as u64))
    }

    pub fn to_u64(&self) -> Option<u64> {
        match &self.0 {
            N::Small(n) => Some(*n),
            N::Big(_) => None,
        }
    }

    /// The value as an index; `None` if it is beyond any possible length.
    pub fn to_usize(&self) -> Option<usize> {
        self.to_u64().and_then(|n| usize::try_from(n).ok())
    }

    /// The value modulo 2^64 (`UInt64.ofNat`).
    pub fn to_u64_wrapping(&self) -> u64 {
        match &self.0 {
            N::Small(n) => *n,
            N::Big(b) => b.iter_u64_digits().next().unwrap_or(0),
        }
    }

    /// The value modulo 2^32 (`UInt32.ofNat`).
    pub fn to_u32_wrapping(&self) -> u32 {
        self.to_u64_wrapping() as u32
    }

    /// The value modulo 2^16 (`UInt16.ofNat`).
    pub fn to_u16_wrapping(&self) -> u16 {
        self.to_u64_wrapping() as u16
    }

    /// The value modulo 2^8 (`UInt8.ofNat`).
    pub fn to_u8_wrapping(&self) -> u8 {
        self.to_u64_wrapping() as u8
    }

    /// The value modulo 2^64, interpreted signed (`Int64.ofNat`).
    pub fn to_i64_wrapping(&self) -> i64 {
        self.to_u64_wrapping() as i64
    }

    /// The value modulo 2^32, interpreted signed (`Int32.ofNat`).
    pub fn to_i32_wrapping(&self) -> i32 {
        self.to_u64_wrapping() as i32
    }

    /// The value modulo 2^16, interpreted signed (`Int16.ofNat`).
    pub fn to_i16_wrapping(&self) -> i16 {
        self.to_u64_wrapping() as i16
    }

    /// The value modulo 2^8, interpreted signed (`Int8.ofNat`).
    pub fn to_i8_wrapping(&self) -> i8 {
        self.to_u64_wrapping() as i8
    }
}

#[cfg(feature = "bigint")]
impl Default for Nat {
    fn default() -> Nat {
        Nat::ZERO
    }
}

#[cfg(feature = "bigint")]
impl From<u64> for Nat {
    fn from(n: u64) -> Nat {
        Nat(N::Small(n))
    }
}

#[cfg(feature = "bigint")]
impl From<BigUint> for Nat {
    fn from(b: BigUint) -> Nat {
        Nat::of_big(b)
    }
}

#[cfg(feature = "bigint")]
impl From<&Nat> for BigUint {
    fn from(n: &Nat) -> BigUint {
        n.to_big()
    }
}

#[cfg(feature = "bigint")]
impl FromStr for Nat {
    type Err = num_bigint::ParseBigIntError;
    fn from_str(s: &str) -> Result<Nat, Self::Err> {
        match s.parse::<u64>() {
            Ok(n) => Ok(Nat(N::Small(n))),
            Err(_) if s.len() > DIGITS_DIRECT && s.bytes().all(|b| b.is_ascii_digit()) => {
                Ok(Nat::of_big(parse_decimal(s.as_bytes())))
            }
            Err(_) => s.parse::<BigUint>().map(Nat::of_big),
        }
    }
}

/// Digit strings up to this long are parsed by num-bigint directly.
#[cfg(feature = "bigint")]
const DIGITS_DIRECT: usize = 1000;

/// The value of a string of ASCII decimal digits. num-bigint's own parse is
/// quadratic in the length (a 400,000-digit JSON string took 4 s); this one
/// splits the digits in two (the low half `DIGITS_DIRECT · 2^k` digits
/// long), parses each half, and combines them as `high · 10^(that) + low`
/// with the powers computed once by squaring: M(n) log n, as fast as
/// num-bigint's multiplication allows (docs/costs.md).
#[cfg(feature = "bigint")]
fn parse_decimal(d: &[u8]) -> BigUint {
    // pows[k] = 10^(DIGITS_DIRECT · 2^k), up to the first at least as long as `d`
    let mut pows = vec![BigUint::from(10u32).pow(DIGITS_DIRECT as u32)];
    while DIGITS_DIRECT << pows.len() < d.len() {
        let last = &pows[pows.len() - 1];
        let next = last * last;
        pows.push(next);
    }
    fn go(d: &[u8], pows: &[BigUint]) -> BigUint {
        if d.len() <= DIGITS_DIRECT {
            return BigUint::parse_bytes(d, 10).unwrap_or_default();
        }
        // the largest k with DIGITS_DIRECT · 2^k < len: the high part is at
        // most as long as the low one
        let mut k = 0;
        while DIGITS_DIRECT << (k + 1) < d.len() {
            k += 1;
        }
        let (hi, lo) = d.split_at(d.len() - (DIGITS_DIRECT << k));
        go(hi, pows) * &pows[k] + go(lo, pows)
    }
    go(d, &pows)
}

#[cfg(feature = "bigint")]
impl fmt::Display for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            N::Small(n) => fmt::Display::fmt(n, f),
            N::Big(b) => fmt::Display::fmt(b, f),
        }
    }
}

#[cfg(feature = "bigint")]
impl fmt::Debug for Nat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[cfg(feature = "bigint")]
impl Ord for Nat {
    fn cmp(&self, other: &Nat) -> Ordering {
        match (&self.0, &other.0) {
            (N::Small(a), N::Small(b)) => a.cmp(b),
            (N::Small(_), N::Big(_)) => Ordering::Less,
            (N::Big(_), N::Small(_)) => Ordering::Greater,
            (N::Big(a), N::Big(b)) => a.cmp(b),
        }
    }
}

#[cfg(feature = "bigint")]
impl PartialOrd for Nat {
    fn partial_cmp(&self, other: &Nat) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg(feature = "bigint")]
impl PartialEq<u64> for Nat {
    fn eq(&self, other: &u64) -> bool {
        self.0 == N::Small(*other)
    }
}

#[cfg(feature = "bigint")]
impl PartialEq<Nat> for u64 {
    fn eq(&self, other: &Nat) -> bool {
        other == self
    }
}

#[cfg(feature = "bigint")]
impl PartialOrd<u64> for Nat {
    fn partial_cmp(&self, other: &u64) -> Option<Ordering> {
        Some(self.cmp(&Nat::from(*other)))
    }
}

#[cfg(feature = "bigint")]
impl PartialOrd<Nat> for u64 {
    fn partial_cmp(&self, other: &Nat) -> Option<Ordering> {
        Some(Nat::from(*self).cmp(other))
    }
}

#[cfg(feature = "bigint")]
fn nat_add(a: &Nat, b: &Nat) -> Nat {
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0)
        && let Some(z) = x.checked_add(*y)
    {
        return Nat(N::Small(z));
    }
    Nat::of_big(a.to_big() + b.to_big())
}

#[cfg(feature = "bigint")]
/// Truncates at zero: `3 - 5 = 0`.
fn nat_sub(a: &Nat, b: &Nat) -> Nat {
    if a <= b {
        return Nat::ZERO;
    }
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0) {
        return Nat(N::Small(x - y));
    }
    Nat::of_big(a.to_big() - b.to_big())
}

#[cfg(feature = "bigint")]
fn nat_mul(a: &Nat, b: &Nat) -> Nat {
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0)
        && let Some(z) = x.checked_mul(*y)
    {
        return Nat(N::Small(z));
    }
    Nat::of_big(a.to_big() * b.to_big())
}

#[cfg(feature = "bigint")]
/// Division by zero is zero.
fn nat_div(a: &Nat, b: &Nat) -> Nat {
    if *b == 0 {
        return Nat::ZERO;
    }
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0) {
        return Nat(N::Small(x / y));
    }
    Nat::of_big(a.to_big() / b.to_big())
}

#[cfg(feature = "bigint")]
/// Modulo zero is the dividend.
fn nat_rem(a: &Nat, b: &Nat) -> Nat {
    if *b == 0 {
        return a.clone();
    }
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0) {
        return Nat(N::Small(x % y));
    }
    Nat::of_big(a.to_big() % b.to_big())
}

#[cfg(feature = "bigint")]
fn nat_shl(a: &Nat, b: &Nat) -> Nat {
    if *a == 0 {
        return Nat::ZERO;
    }
    let s = b.to_usize().expect("leanto: shift amount out of range");
    if let N::Small(x) = &a.0
        && s < 64
        && x.leading_zeros() as usize >= s
    {
        return Nat(N::Small(x << s));
    }
    Nat::of_big(a.to_big() << s)
}

#[cfg(feature = "bigint")]
fn nat_shr(a: &Nat, b: &Nat) -> Nat {
    let Some(s) = b.to_u64() else {
        return Nat::ZERO;
    };
    match &a.0 {
        N::Small(x) => Nat(N::Small(if s >= 64 { 0 } else { x >> s })),
        N::Big(x) => match usize::try_from(s) {
            Ok(s) => Nat::of_big(&**x >> s),
            Err(_) => Nat::ZERO,
        },
    }
}

#[cfg(feature = "bigint")]
fn nat_and(a: &Nat, b: &Nat) -> Nat {
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0) {
        return Nat(N::Small(x & y));
    }
    Nat::of_big(a.to_big() & b.to_big())
}

#[cfg(feature = "bigint")]
fn nat_or(a: &Nat, b: &Nat) -> Nat {
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0) {
        return Nat(N::Small(x | y));
    }
    Nat::of_big(a.to_big() | b.to_big())
}

#[cfg(feature = "bigint")]
fn nat_xor(a: &Nat, b: &Nat) -> Nat {
    if let (N::Small(x), N::Small(y)) = (&a.0, &b.0) {
        return Nat(N::Small(x ^ y));
    }
    Nat::of_big(a.to_big() ^ b.to_big())
}

#[cfg(feature = "bigint")]
impl Nat {
    /// `Nat.pow`: `0 ^ 0 = 1`.
    pub fn pow(&self, e: &Nat) -> Nat {
        if let N::Small(x) = &self.0
            && *x <= 1
        {
            return if *e == 0 { Nat::from(1) } else { self.clone() };
        }
        let e = u32::try_from(e.to_u64().expect("leanto: exponent out of range"))
            .expect("leanto: exponent out of range");
        if let N::Small(x) = &self.0
            && let Some(z) = x.checked_pow(e)
        {
            return Nat(N::Small(z));
        }
        Nat::of_big(self.to_big().pow(e))
    }
}

#[cfg(feature = "bigint")]
/// `impl Op<R> for L` for owned and borrowed operands, through `f(&L, &R)`.
macro_rules! binop {
    ($ty:ty, $tr:ident, $m:ident, $f:ident, $lit:ty) => {
        impl $tr<$ty> for $ty {
            type Output = $ty;
            fn $m(self, b: $ty) -> $ty {
                $f(&self, &b)
            }
        }
        impl $tr<&$ty> for $ty {
            type Output = $ty;
            fn $m(self, b: &$ty) -> $ty {
                $f(&self, b)
            }
        }
        impl $tr<$ty> for &$ty {
            type Output = $ty;
            fn $m(self, b: $ty) -> $ty {
                $f(self, &b)
            }
        }
        impl $tr<&$ty> for &$ty {
            type Output = $ty;
            fn $m(self, b: &$ty) -> $ty {
                $f(self, b)
            }
        }
        impl $tr<$lit> for $ty {
            type Output = $ty;
            fn $m(self, b: $lit) -> $ty {
                $f(&self, &<$ty>::from(b))
            }
        }
        impl $tr<$lit> for &$ty {
            type Output = $ty;
            fn $m(self, b: $lit) -> $ty {
                $f(self, &<$ty>::from(b))
            }
        }
        impl $tr<$ty> for $lit {
            type Output = $ty;
            fn $m(self, b: $ty) -> $ty {
                $f(&<$ty>::from(self), &b)
            }
        }
        impl $tr<&$ty> for $lit {
            type Output = $ty;
            fn $m(self, b: &$ty) -> $ty {
                $f(&<$ty>::from(self), b)
            }
        }
    };
}

#[cfg(feature = "bigint")]
binop!(Nat, Add, add, nat_add, u64);
#[cfg(feature = "bigint")]
binop!(Nat, Sub, sub, nat_sub, u64);
#[cfg(feature = "bigint")]
binop!(Nat, Mul, mul, nat_mul, u64);
#[cfg(feature = "bigint")]
binop!(Nat, Div, div, nat_div, u64);
#[cfg(feature = "bigint")]
binop!(Nat, Rem, rem, nat_rem, u64);
#[cfg(feature = "bigint")]
binop!(Nat, Shl, shl, nat_shl, u64);
#[cfg(feature = "bigint")]
binop!(Nat, Shr, shr, nat_shr, u64);
#[cfg(feature = "bigint")]
binop!(Nat, BitAnd, bitand, nat_and, u64);
#[cfg(feature = "bigint")]
binop!(Nat, BitOr, bitor, nat_or, u64);
#[cfg(feature = "bigint")]
binop!(Nat, BitXor, bitxor, nat_xor, u64);

// ---------------------------------------------------------------------------
// Int

#[cfg(feature = "bigint")]
/// Lean's `Int`: an integer of any size.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Int(I);

#[cfg(feature = "bigint")]
/// Invariant: `Big` only holds values outside the `i64` range.
#[derive(Clone, PartialEq, Eq, Hash)]
enum I {
    Small(i64),
    Big(Arc<BigInt>),
}

#[cfg(feature = "bigint")]
impl Int {
    pub const ZERO: Int = Int(I::Small(0));

    fn of_big(b: BigInt) -> Int {
        match b.to_i64() {
            Some(n) => Int(I::Small(n)),
            None => Int(I::Big(Arc::new(b))),
        }
    }

    fn to_big(&self) -> BigInt {
        match &self.0 {
            I::Small(n) => BigInt::from(*n),
            I::Big(b) => (**b).clone(),
        }
    }

    /// A literal too large for `i64`.
    pub fn lit(digits: &str) -> Int {
        digits.parse().expect("a decimal literal")
    }

    pub fn to_i64(&self) -> Option<i64> {
        match &self.0 {
            I::Small(n) => Some(*n),
            I::Big(_) => None,
        }
    }

    /// `Int.toNat`: negative values become 0.
    pub fn to_nat(&self) -> Nat {
        match &self.0 {
            I::Small(n) => Nat::from(u64::try_from(*n).unwrap_or(0)),
            I::Big(b) => b.to_biguint().map(Nat::of_big).unwrap_or(Nat::ZERO),
        }
    }

    /// `Int.natAbs`.
    pub fn nat_abs(&self) -> Nat {
        match &self.0 {
            I::Small(n) => Nat::from(n.unsigned_abs()),
            I::Big(b) => Nat::of_big(b.magnitude().clone()),
        }
    }
}

#[cfg(feature = "bigint")]
impl Default for Int {
    fn default() -> Int {
        Int::ZERO
    }
}

#[cfg(feature = "bigint")]
impl From<i64> for Int {
    fn from(n: i64) -> Int {
        Int(I::Small(n))
    }
}

/// `IntN.ofInt`: `i` modulo the width, interpreted signed (twos-complement
/// low `bits` bits). Needs `bigint`; the caller uses `Int`, which requires it.
#[cfg(feature = "bigint")]
fn sint_from_big(bits: u32, b: &BigInt) -> i64 {
    let mask = (BigInt::one() << bits) - BigInt::one();
    let masked = b & mask; // the low `bits` bits, twos-complement
    if bits >= 64 {
        return masked.to_u64().unwrap_or(0) as i64;
    }
    let v = masked.to_u64().unwrap_or(0);
    let half = 1i64 << (bits - 1);
    if v >= half as u64 { (v as i64) - (1i64 << bits) } else { v as i64 }
}

/// `Int8.ofInt`.
#[cfg(feature = "bigint")]
pub fn sint_of_int8(i: &Int) -> i8 { sint_from_big(8, &i.to_big()) as i8 }
/// `Int16.ofInt`.
#[cfg(feature = "bigint")]
pub fn sint_of_int16(i: &Int) -> i16 { sint_from_big(16, &i.to_big()) as i16 }
/// `Int32.ofInt`.
#[cfg(feature = "bigint")]
pub fn sint_of_int32(i: &Int) -> i32 { sint_from_big(32, &i.to_big()) as i32 }
/// `Int64.ofInt`.
#[cfg(feature = "bigint")]
pub fn sint_of_int64(i: &Int) -> i64 { sint_from_big(64, &i.to_big()) }

/// `IntN.pow`: `a^n` with each multiply wrapped to the width; `n` is a `Nat`
/// (any size; squared over its bits).
#[cfg(feature = "bigint")]
fn sint_pow_generic(bits: u32, a: i64, n: &Nat) -> i64 {
    let mut acc = sint_from_big(bits, &BigInt::from(1));
    let mut base = a;
    let e = n.to_big();
    for i in 0..e.bits() {
        if e.bit(i) { acc = sint_mul_by(acc, base, bits); }
        base = sint_mul_by(base, base, bits);
    }
    acc
}

#[cfg(feature = "bigint")]
fn sint_mul_by(a: i64, b: i64, bits: u32) -> i64 {
    match bits {
        8 => (a as i8).wrapping_mul(b as i8) as i64,
        16 => (a as i16).wrapping_mul(b as i16) as i64,
        32 => (a as i32).wrapping_mul(b as i32) as i64,
        _ => a.wrapping_mul(b),
    }
}

#[cfg(feature = "bigint")]
pub fn sint_pow8(a: i8, n: &Nat) -> i8 { sint_pow_generic(8, a as i64, n) as i8 }
#[cfg(feature = "bigint")]
pub fn sint_pow16(a: i16, n: &Nat) -> i16 { sint_pow_generic(16, a as i64, n) as i16 }
#[cfg(feature = "bigint")]
pub fn sint_pow32(a: i32, n: &Nat) -> i32 { sint_pow_generic(32, a as i64, n) as i32 }
#[cfg(feature = "bigint")]
pub fn sint_pow64(a: i64, n: &Nat) -> i64 { sint_pow_generic(64, a, n) }

/// `Int8.toFloat`: exact.
pub fn float_from_int8(n: i8) -> f64 { n as f64 }
/// `Int16.toFloat`: exact.
pub fn float_from_int16(n: i16) -> f64 { n as f64 }
/// `Int32.toFloat`: exact.
pub fn float_from_int32(n: i32) -> f64 { n as f64 }
/// `Int64.toFloat`: the nearest `f64` (ties to even).
pub fn float_from_int64(n: i64) -> f64 { n as f64 }

#[cfg(feature = "bigint")]
impl From<Nat> for Int {
    fn from(n: Nat) -> Int {
        match n.0 {
            N::Small(x) => match i64::try_from(x) {
                Ok(y) => Int(I::Small(y)),
                Err(_) => Int(I::Big(Arc::new(BigInt::from(x)))),
            },
            N::Big(b) => Int(I::Big(Arc::new(BigInt::from((*b).clone())))),
        }
    }
}

#[cfg(feature = "bigint")]
impl From<BigInt> for Int {
    fn from(b: BigInt) -> Int {
        Int::of_big(b)
    }
}

#[cfg(feature = "bigint")]
impl FromStr for Int {
    type Err = num_bigint::ParseBigIntError;
    fn from_str(s: &str) -> Result<Int, Self::Err> {
        match s.parse::<i64>() {
            Ok(n) => Ok(Int(I::Small(n))),
            Err(_) => {
                let (neg, d) = match s.strip_prefix('-') {
                    Some(d) => (true, d),
                    None => (false, s),
                };
                if d.len() > DIGITS_DIRECT && d.bytes().all(|b| b.is_ascii_digit()) {
                    let m = BigInt::from(parse_decimal(d.as_bytes()));
                    Ok(Int::of_big(if neg { -m } else { m }))
                } else {
                    s.parse::<BigInt>().map(Int::of_big)
                }
            }
        }
    }
}

#[cfg(feature = "bigint")]
impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            I::Small(n) => fmt::Display::fmt(n, f),
            I::Big(b) => fmt::Display::fmt(b, f),
        }
    }
}

#[cfg(feature = "bigint")]
impl fmt::Debug for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[cfg(feature = "bigint")]
impl Ord for Int {
    fn cmp(&self, other: &Int) -> Ordering {
        match (&self.0, &other.0) {
            (I::Small(a), I::Small(b)) => a.cmp(b),
            _ => self.to_big().cmp(&other.to_big()),
        }
    }
}

#[cfg(feature = "bigint")]
impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Int) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg(feature = "bigint")]
impl PartialEq<i64> for Int {
    fn eq(&self, other: &i64) -> bool {
        self.0 == I::Small(*other)
    }
}

#[cfg(feature = "bigint")]
impl PartialEq<Int> for i64 {
    fn eq(&self, other: &Int) -> bool {
        other == self
    }
}

#[cfg(feature = "bigint")]
impl PartialOrd<i64> for Int {
    fn partial_cmp(&self, other: &i64) -> Option<Ordering> {
        Some(self.cmp(&Int::from(*other)))
    }
}

#[cfg(feature = "bigint")]
impl PartialOrd<Int> for i64 {
    fn partial_cmp(&self, other: &Int) -> Option<Ordering> {
        Some(Int::from(*self).cmp(other))
    }
}

#[cfg(feature = "bigint")]
fn int_add(a: &Int, b: &Int) -> Int {
    if let (I::Small(x), I::Small(y)) = (&a.0, &b.0)
        && let Some(z) = x.checked_add(*y)
    {
        return Int(I::Small(z));
    }
    Int::of_big(a.to_big() + b.to_big())
}

#[cfg(feature = "bigint")]
fn int_sub(a: &Int, b: &Int) -> Int {
    if let (I::Small(x), I::Small(y)) = (&a.0, &b.0)
        && let Some(z) = x.checked_sub(*y)
    {
        return Int(I::Small(z));
    }
    Int::of_big(a.to_big() - b.to_big())
}

#[cfg(feature = "bigint")]
fn int_mul(a: &Int, b: &Int) -> Int {
    if let (I::Small(x), I::Small(y)) = (&a.0, &b.0)
        && let Some(z) = x.checked_mul(*y)
    {
        return Int(I::Small(z));
    }
    Int::of_big(a.to_big() * b.to_big())
}

#[cfg(feature = "bigint")]
/// Euclidean division (`Int.ediv`): the remainder is never negative.
/// Division by zero is zero.
fn int_div(a: &Int, b: &Int) -> Int {
    if *b == 0 {
        return Int::ZERO;
    }
    if let (I::Small(x), I::Small(y)) = (&a.0, &b.0)
        && let Some(q) = x.checked_div_euclid(*y)
    {
        return Int(I::Small(q));
    }
    let (a, b) = (a.to_big(), b.to_big());
    let (q, r) = a.div_rem(&b);
    Int::of_big(if r.is_negative() {
        if b.is_positive() { q - 1 } else { q + 1 }
    } else {
        q
    })
}

#[cfg(feature = "bigint")]
/// Euclidean remainder (`Int.emod`): in `[0, |b|)`. Modulo zero is the
/// dividend.
fn int_rem(a: &Int, b: &Int) -> Int {
    if *b == 0 {
        return a.clone();
    }
    if let (I::Small(x), I::Small(y)) = (&a.0, &b.0)
        && let Some(r) = x.checked_rem_euclid(*y)
    {
        return Int(I::Small(r));
    }
    let (a, b) = (a.to_big(), b.to_big());
    let r = &a % &b;
    Int::of_big(if r.is_negative() { r + b.abs() } else { r })
}

#[cfg(feature = "bigint")]
fn int_neg(a: &Int) -> Int {
    if let I::Small(x) = &a.0
        && let Some(z) = x.checked_neg()
    {
        return Int(I::Small(z));
    }
    Int::of_big(-a.to_big())
}

#[cfg(feature = "bigint")]
binop!(Int, Add, add, int_add, i64);
#[cfg(feature = "bigint")]
binop!(Int, Sub, sub, int_sub, i64);
#[cfg(feature = "bigint")]
binop!(Int, Mul, mul, int_mul, i64);
#[cfg(feature = "bigint")]
binop!(Int, Div, div, int_div, i64);
#[cfg(feature = "bigint")]
binop!(Int, Rem, rem, int_rem, i64);

#[cfg(feature = "bigint")]
impl Neg for Int {
    type Output = Int;
    fn neg(self) -> Int {
        int_neg(&self)
    }
}

#[cfg(feature = "bigint")]
impl Neg for &Int {
    type Output = Int;
    fn neg(self) -> Int {
        int_neg(self)
    }
}

// ---------------------------------------------------------------------------
// String

#[cfg(feature = "bigint")]
/// `String.length` counts Unicode code points.
pub fn str_length(s: &str) -> Nat {
    Nat::from_usize(s.chars().count())
}

#[cfg(feature = "bigint")]
/// `Char.ofNat`: `'\0'` unless `n` is a Unicode scalar value (not a
/// surrogate, at most U+10FFFF). A `Char` is a `char`.
pub fn char_of_nat(n: &Nat) -> char {
    n.to_u64()
        .and_then(|v| u32::try_from(v).ok())
        .and_then(char::from_u32)
        .unwrap_or('\0')
}

/// `panic!`, `get!`, `xs[i]!` out of range: like Lean, print the message and
/// go on with the type's `default`.
pub fn panic<T>(msg: &str, d: T) -> T {
    eprintln!("{msg}");
    d
}

/// A `!` accessor (`xs[i]!`, `Array.set!`, …): when `ok` is false (out of
/// range), print Lean's panic message; the value is the accessor's own.
pub fn panic_unless<T>(ok: bool, msg: &str, v: T) -> T {
    if !ok {
        eprintln!("{msg}");
    }
    v
}

/// `String.toList`: the code points.
pub fn str_chars(s: &str) -> List<char> {
    s.chars().collect()
}

/// `String.toUTF8`: the string's UTF-8 bytes.
pub fn str_utf8(s: &str) -> List<u8> {
    s.bytes().collect()
}

/// `String.push`.
pub fn str_push(mut s: String, c: char) -> String {
    s.push(c);
    s
}

/// `String.contains` with a string pattern (the empty one occurs everywhere).
pub fn str_contains(s: &str, p: &str) -> bool {
    s.contains(p)
}

/// `String.replace` with a string pattern: the leftmost non-overlapping
/// occurrences, left to right; an empty pattern matches before every code
/// point and at the end, as `str::replace` does.
pub fn str_replace(s: &str, p: &str, r: &str) -> String {
    s.replace(p, r)
}

/// `String.intercalate`: the strings joined with `sep` between them.
pub fn str_intercalate(sep: &str, xs: &List<String>) -> String {
    let mut out = String::new();
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            out.push_str(sep);
        }
        out.push_str(x);
    }
    out
}

// String positions (`String.Pos`): UTF-8 byte offsets, as in Lean, and a
// Rust string's own bytes. Lean's meaning on any offset: mid-character and
// past the end too (docs/design.md §3.4).

#[cfg(feature = "bigint")]
/// `p` as an index if it is below `n`.
fn below(p: &Nat, n: usize) -> Option<usize> {
    p.to_usize().filter(|&i| i < n)
}

#[cfg(feature = "bigint")]
/// `String.utf8ByteSize`.
pub fn str_utf8_size(s: &str) -> Nat {
    Nat::from_usize(s.len())
}

#[cfg(feature = "bigint")]
/// `String.Pos.Raw.isValid`: the end, or the start of a character.
pub fn str_is_valid(s: &str, p: &Nat) -> bool {
    match below(p, s.len()) {
        Some(i) => s.is_char_boundary(i),
        None => p.to_usize() == Some(s.len()),
    }
}

#[cfg(feature = "bigint")]
/// `String.Pos.Raw.get`: the character starting at byte `p`, else `'A'`.
pub fn str_get(s: &str, p: &Nat) -> char {
    match below(p, s.len()) {
        Some(i) if s.is_char_boundary(i) => s[i..].chars().next().unwrap_or('A'),
        _ => 'A',
    }
}

#[cfg(feature = "bigint")]
/// `String.Pos.Raw.prev`: the start of the character before `p` (of the one
/// `p` is inside), `p - 1` past the end, `0` at `0`.
pub fn str_prev(s: &str, p: &Nat) -> Nat {
    match p.to_usize() {
        Some(0) => Nat::from_usize(0),
        Some(i) if i <= s.len() => {
            let mut j = i - 1;
            while j > 0 && !s.is_char_boundary(j) {
                j -= 1;
            }
            Nat::from_usize(j)
        }
        _ => p.clone() - Nat::from_usize(1),
    }
}

#[cfg(feature = "bigint")]
/// `String.Pos.Raw.extract`: the bytes from `b` to `e`; nothing unless `b`
/// starts a character before `e`, and up to the end if `e` is not a position.
pub fn str_extract(s: &str, b: &Nat, e: &Nat) -> String {
    match below(b, s.len()) {
        Some(i) if b < e && s.is_char_boundary(i) => {
            let end = below(e, s.len()).filter(|&j| s.is_char_boundary(j)).unwrap_or(s.len());
            s[i..end].to_string()
        }
        _ => String::new(),
    }
}

#[cfg(feature = "bigint")]
/// `p` as an index if it is a valid position of `s` (the start of a
/// character, or the end). A search from any other offset (only a host
/// passing a bare `Nat` has one) finds nothing, as Lean's searches from a
/// `String.Pos.Raw` do (`Substring.Raw.toSlice?` is `none`).
fn valid_pos(s: &str, p: &Nat) -> Option<usize> {
    p.to_usize().filter(|&i| i <= s.len() && s.is_char_boundary(i))
}

#[cfg(feature = "bigint")]
/// `find?` and `Pos.find` with a `Char` or a predicate: the first position at
/// or after `q` whose character satisfies `p`.
pub fn str_find(s: &str, p: &dyn Fn(char) -> bool, q: &Nat) -> Option<Nat> {
    let i = valid_pos(s, q)?;
    s[i..].char_indices().find(|&(_, c)| p(c)).map(|(j, _)| Nat::from_usize(i + j))
}

#[cfg(feature = "bigint")]
/// `revFind?` and `Pos.revFind?`: the last position before `q` whose
/// character satisfies `p`.
pub fn str_rev_find(s: &str, p: &dyn Fn(char) -> bool, q: &Nat) -> Option<Nat> {
    let i = valid_pos(s, q)?;
    s[..i].char_indices().rev().find(|&(_, c)| p(c)).map(|(j, _)| Nat::from_usize(j))
}

#[cfg(feature = "bigint")]
/// `find?` and `Pos.find` with a string: where `pat` first occurs at or after
/// `q` (the empty string occurs at `q`).
pub fn str_find_str(s: &str, pat: &str, q: &Nat) -> Option<Nat> {
    let i = valid_pos(s, q)?;
    s[i..].find(pat).map(|j| Nat::from_usize(i + j))
}

/// `String.splitOn`: an empty separator gives `[s]`; otherwise the parts
/// between the leftmost non-overlapping occurrences.
pub fn str_split_on(s: &str, sep: &str) -> List<String> {
    if sep.is_empty() {
        return List::from(vec![s.to_string()]);
    }
    s.split(sep).map(String::from).collect()
}

// ---------------------------------------------------------------------------
// List

/// Lean's `List` and `Array`: an immutable sequence. Reading goes through
/// `Deref` to a `VecDeque` (`len`, `iter`, `contains`, `xs[i]`); every update
/// returns a new list, done in place when this one is not shared.
///
/// A `VecDeque` rather than a `Vec`: Lean's tail-recursive library code
/// builds lists with `x :: acc`, which is O(1) at the front of a deque.
pub struct List<T>(ManuallyDrop<Arc<VecDeque<T>>>);

impl<T> List<T> {
    pub fn new() -> List<T> {
        List::wrap(VecDeque::new())
    }

    fn wrap(v: VecDeque<T>) -> List<T> {
        List(ManuallyDrop::new(Arc::new(v)))
    }

    fn into_arc(self) -> Arc<VecDeque<T>> {
        let mut me = ManuallyDrop::new(self);
        // SAFETY: `me` is never used or dropped again
        unsafe { ManuallyDrop::take(&mut me.0) }
    }

    #[cfg(feature = "bigint")]
    /// `List.length` / `Array.size`.
    pub fn length(&self) -> Nat {
        Nat::from_usize(self.0.len())
    }
}

impl<T> Default for List<T> {
    fn default() -> List<T> {
        List::new()
    }
}

impl<T> Clone for List<T> {
    fn clone(&self) -> List<T> {
        List(ManuallyDrop::new(Arc::clone(&self.0)))
    }
}

impl<T> Deref for List<T> {
    type Target = VecDeque<T>;
    fn deref(&self) -> &VecDeque<T> {
        &self.0
    }
}

impl<T: PartialEq> PartialEq for List<T> {
    fn eq(&self, other: &List<T>) -> bool {
        deep_eq::<VecDeque<T>>(&self.0, &other.0)
    }
}

impl<T: Eq> Eq for List<T> {}

/// Lexicographic, for `Map` keys (Lean's order is not involved).
impl<T: PartialOrd> PartialOrd for List<T> {
    fn partial_cmp(&self, other: &List<T>) -> Option<std::cmp::Ordering> {
        deep_partial_cmp::<VecDeque<T>>(&self.0, &other.0)
    }
}

impl<T: Ord> Ord for List<T> {
    fn cmp(&self, other: &List<T>) -> std::cmp::Ordering {
        deep_cmp::<VecDeque<T>>(&self.0, &other.0)
    }
}

impl<T: std::hash::Hash> std::hash::Hash for List<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        deep_hash::<VecDeque<T>, H>(&self.0, state)
    }
}

impl<T: fmt::Debug> fmt::Debug for List<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // a `VecDeque` prints as a slice does
        deep_fmt::<VecDeque<T>>(&self.0, f)
    }
}

/// The last reference to a list of lists of … drops its elements from a loop
/// past [`DEEP_SEGMENT`] levels (`deep_drop`).
impl<T> Drop for List<T> {
    fn drop(&mut self) {
        // SAFETY: `self.0` is not used again
        deep_drop(unsafe { ManuallyDrop::take(&mut self.0) });
    }
}

impl<T> From<Vec<T>> for List<T> {
    fn from(v: Vec<T>) -> List<T> {
        List::wrap(VecDeque::from(v))
    }
}

impl<T, const K: usize> From<[T; K]> for List<T> {
    fn from(v: [T; K]) -> List<T> {
        List::wrap(VecDeque::from(v))
    }
}

impl<T> FromIterator<T> for List<T> {
    fn from_iter<It: IntoIterator<Item = T>>(it: It) -> List<T> {
        List::wrap(it.into_iter().collect())
    }
}

impl<'a, T> IntoIterator for &'a List<T> {
    type Item = &'a T;
    type IntoIter = std::collections::vec_deque::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

/// Owned iteration: moves the elements out when the list is not shared,
/// clones them otherwise.
pub enum IntoIter<T> {
    Owned(std::collections::vec_deque::IntoIter<T>),
    Shared(Arc<VecDeque<T>>, usize),
}

impl<T: Clone> Iterator for IntoIter<T> {
    type Item = T;
    fn next(&mut self) -> Option<T> {
        match self {
            IntoIter::Owned(it) => it.next(),
            IntoIter::Shared(xs, i) => {
                let x = xs.get(*i).cloned();
                *i += 1;
                x
            }
        }
    }
}

impl<T: Clone> IntoIterator for List<T> {
    type Item = T;
    type IntoIter = IntoIter<T>;
    fn into_iter(self) -> IntoIter<T> {
        match Arc::try_unwrap(self.into_arc()) {
            Ok(v) => IntoIter::Owned(v.into_iter()),
            Err(xs) => IntoIter::Shared(xs, 0),
        }
    }
}

#[cfg(feature = "bigint")]
/// A `start`/`stop` range of an `Array` function: `stop` is clamped to the
/// size, and an empty range is empty.
fn range_of(len: usize, start: &Nat, stop: &Nat) -> std::ops::Range<usize> {
    let stop = stop.to_usize().unwrap_or(usize::MAX).min(len);
    let start = start.to_usize().unwrap_or(usize::MAX).min(stop);
    start..stop
}

impl<T: Clone> List<T> {
    fn make_mut(&mut self) -> &mut VecDeque<T> {
        Arc::make_mut(&mut self.0)
    }

    fn into_deque(self) -> VecDeque<T> {
        Arc::unwrap_or_clone(self.into_arc())
    }

    /// `head :: tail`.
    pub fn cons(head: T, mut tail: List<T>) -> List<T> {
        tail.make_mut().push_front(head);
        tail
    }

    /// `Array.push`.
    pub fn push(mut self, x: T) -> List<T> {
        self.make_mut().push_back(x);
        self
    }

    /// Drop the last element (the stacks of a recursive function turned into
    /// a loop by leanto's Unrecurse pass; unshared, so in place).
    pub fn pop(mut self) -> List<T> {
        self.make_mut().pop_back();
        self
    }

    /// The top of a stack, popped and moved out (no clone: `stack_take`).
    pub fn take_last(&mut self) -> T {
        self.make_mut().pop_back().unwrap()
    }

    /// `xs ++ ys`.
    pub fn append(mut self, ys: List<T>) -> List<T> {
        if self.is_empty() {
            return ys;
        }
        self.make_mut().extend(ys);
        self
    }

    pub fn reverse(mut self) -> List<T> {
        let v = self.make_mut();
        v.make_contiguous().reverse();
        self
    }

    pub fn map<U>(self, f: impl FnMut(T) -> U) -> List<U> {
        self.into_iter().map(f).collect()
    }

    pub fn filter(self, mut p: impl FnMut(&T) -> bool) -> List<T> {
        self.into_iter().filter(|x| p(x)).collect()
    }

    pub fn filter_map<U>(self, f: impl FnMut(T) -> Option<U>) -> List<U> {
        self.into_iter().filter_map(f).collect()
    }

    /// `List.foldl f init xs`.
    pub fn fold<B>(self, init: B, f: impl FnMut(B, T) -> B) -> B {
        self.into_iter().fold(init, f)
    }

    /// The predicates of `any`, `all`, `find`, `filter` and `partition` (and
    /// their `_range` forms) borrow each element: nothing is cloned to test it.
    pub fn any(&self, p: impl FnMut(&T) -> bool) -> bool {
        self.iter().any(p)
    }

    pub fn all(&self, p: impl FnMut(&T) -> bool) -> bool {
        self.iter().all(p)
    }

    /// `List.find?`.
    pub fn find(&self, mut p: impl FnMut(&T) -> bool) -> Option<T> {
        self.iter().find(|x| p(x)).cloned()
    }

    /// (elements satisfying `p`, the rest), in order.
    pub fn partition(self, mut p: impl FnMut(&T) -> bool) -> (List<T>, List<T>) {
        let (yes, no): (Vec<T>, Vec<T>) = self.into_iter().partition(|x| p(x));
        (List::from(yes), List::from(no))
    }

    /// `List.zip`: up to the shorter length.
    pub fn zip<U: Clone>(self, ys: List<U>) -> List<(T, U)> {
        self.into_iter().zip(ys).collect()
    }

    /// `List.foldr f init xs`: from the right, without recursion.
    pub fn foldr<B>(self, init: B, mut f: impl FnMut(T, B) -> B) -> B {
        let xs: Vec<T> = self.into_iter().collect();
        xs.into_iter().rev().fold(init, |acc, x| f(x, acc))
    }

    #[cfg(feature = "bigint")]
    /// `List.mapIdx`/`Array.mapIdx`: `f` gets each element's index.
    pub fn map_idx<U>(self, mut f: impl FnMut(Nat, T) -> U) -> List<U> {
        self.into_iter().enumerate().map(|(i, x)| f(Nat::from_usize(i), x)).collect()
    }

    #[cfg(feature = "bigint")]
    /// `List.zipIdx xs n`: each element with its index plus `n`.
    pub fn zip_idx(self, n: &Nat) -> List<(T, Nat)> {
        self.into_iter().enumerate().map(|(i, x)| (x, n.clone() + Nat::from_usize(i))).collect()
    }

    /// `List.zipWith f xs ys`: up to the shorter length.
    pub fn zip_with<U: Clone, V>(self, ys: List<U>, mut f: impl FnMut(T, U) -> V) -> List<V> {
        self.into_iter().zip(ys).map(|(x, y)| f(x, y)).collect()
    }

    /// `List.head?`.
    pub fn head(&self) -> Option<T> {
        self.front().cloned()
    }

    /// `List.getLast?` / `Array.back?`.
    pub fn last(&self) -> Option<T> {
        self.back().cloned()
    }

    /// `List.headD`.
    pub fn head_d(&self, d: T) -> T {
        self.head().unwrap_or(d)
    }

    #[cfg(feature = "bigint")]
    /// `xs[i]` with a proof that `i` is in range.
    pub fn at(&self, i: &Nat) -> T {
        self.get_nat(i).expect("leanto: index in range")
    }

    #[cfg(feature = "bigint")]
    /// `xs[i]?`.
    pub fn get_nat(&self, i: &Nat) -> Option<T> {
        i.to_usize().and_then(|i| self.get(i)).cloned()
    }

    #[cfg(feature = "bigint")]
    /// `xs.getD i d`, and `xs[i]!` (out of range, Lean panics: it prints a
    /// message, then continues with `default`; this returns `default`).
    pub fn get_d(&self, i: &Nat, d: T) -> T {
        self.get_nat(i).unwrap_or(d)
    }

    #[cfg(feature = "bigint")]
    /// `List.take`.
    pub fn take(self, n: &Nat) -> List<T> {
        let n = n.to_usize().unwrap_or(usize::MAX);
        if n >= self.len() {
            return self;
        }
        let mut v = self.into_deque();
        v.truncate(n);
        List::wrap(v)
    }

    #[cfg(feature = "bigint")]
    /// `List.drop`.
    pub fn drop(self, n: &Nat) -> List<T> {
        self.skip(n.to_usize().unwrap_or(usize::MAX))
    }

    /// The list from index `i` on (a list cursor's remaining elements).
    pub fn skip(self, i: usize) -> List<T> {
        if i == 0 {
            return self;
        }
        if i >= self.len() {
            return List::new();
        }
        let mut v = self.into_deque();
        v.drain(..i);
        List::wrap(v)
    }

    #[cfg(feature = "bigint")]
    /// `Array.extract xs start stop`.
    pub fn extract(self, start: &Nat, stop: &Nat) -> List<T> {
        let r = range_of(self.len(), start, stop);
        if r.start == 0 && r.end == self.len() {
            return self;
        }
        self.iter().skip(r.start).take(r.len()).cloned().collect()
    }

    #[cfg(feature = "bigint")]
    /// `List.eraseIdx`: out of range leaves the list unchanged.
    pub fn erase_idx(mut self, i: &Nat) -> List<T> {
        if let Some(i) = i.to_usize().filter(|i| *i < self.len()) {
            self.make_mut().remove(i);
        }
        self
    }

    #[cfg(feature = "bigint")]
    /// `Array.eraseIdx!`: out of range, Lean panics and returns `default`,
    /// the empty array; this returns the empty array.
    pub fn erase_idx_bang(self, i: &Nat) -> List<T> {
        match i.to_usize().filter(|i| *i < self.len()) {
            Some(_) => self.erase_idx(i),
            None => List::new(),
        }
    }

    #[cfg(feature = "bigint")]
    /// `Array.set!`: out of range leaves the array unchanged.
    pub fn set(mut self, i: &Nat, v: T) -> List<T> {
        if let Some(i) = i.to_usize().filter(|i| *i < self.len()) {
            self.make_mut()[i] = v;
        }
        self
    }

    #[cfg(feature = "bigint")]
    /// `Array.modify`: out of range leaves the array unchanged.
    pub fn modify(mut self, i: &Nat, f: impl FnOnce(T) -> T) -> List<T> {
        if let Some(i) = i.to_usize().filter(|i| *i < self.len()) {
            // take the element out (the last one fills its slot), so that
            // `f` gets it unshared when this list is: cloning it instead
            // would make `f` copy it to update it
            let v = self.make_mut();
            let x = v.swap_remove_back(i).expect("i < len");
            v.push_back(f(x));
            let last = v.len() - 1;
            v.swap(i, last);
        }
        self
    }

    #[cfg(feature = "bigint")]
    /// `Array.foldl f init xs start stop`.
    pub fn fold_range<B>(self, init: B, f: impl FnMut(B, T) -> B, start: &Nat, stop: &Nat) -> B {
        let r = range_of(self.len(), start, stop);
        self.into_iter().skip(r.start).take(r.len()).fold(init, f)
    }

    #[cfg(feature = "bigint")]
    /// `Array.any xs p start stop`.
    pub fn any_range(&self, p: impl FnMut(&T) -> bool, start: &Nat, stop: &Nat) -> bool {
        let r = range_of(self.len(), start, stop);
        self.range(r).any(p)
    }

    #[cfg(feature = "bigint")]
    /// `Array.all xs p start stop`.
    pub fn all_range(&self, p: impl FnMut(&T) -> bool, start: &Nat, stop: &Nat) -> bool {
        let r = range_of(self.len(), start, stop);
        self.range(r).all(p)
    }

    #[cfg(feature = "bigint")]
    /// `Array.filter p xs start stop`.
    pub fn filter_range(self, mut p: impl FnMut(&T) -> bool, start: &Nat, stop: &Nat) -> List<T> {
        let r = range_of(self.len(), start, stop);
        self.range(r).filter(|x| p(x)).cloned().collect()
    }

    #[cfg(feature = "bigint")]
    /// `List.replicate n a`.
    pub fn replicate(n: &Nat, a: T) -> List<T> {
        let n = n.to_usize().expect("leanto: length out of range");
        List::wrap(std::iter::repeat_n(a, n).collect())
    }

    /// `List.mergeSort`, the same algorithm as Lean's (so the result is the
    /// same even when `le` is not a total preorder): split after
    /// `(n + 1) / 2`, merge taking from the left when `le x y`. Stable.
    pub fn merge_sort(self, mut le: impl FnMut(T, T) -> bool) -> List<T> {
        fn sort<T: Clone>(xs: Vec<T>, le: &mut impl FnMut(T, T) -> bool) -> Vec<T> {
            if xs.len() < 2 {
                return xs;
            }
            let mut l = xs;
            let r = l.split_off(l.len().div_ceil(2));
            let (l, r) = (sort(l, le), sort(r, le));
            let mut out = Vec::with_capacity(l.len() + r.len());
            let (mut i, mut j) = (0, 0);
            while i < l.len() && j < r.len() {
                if le(l[i].clone(), r[j].clone()) {
                    out.push(l[i].clone());
                    i += 1;
                } else {
                    out.push(r[j].clone());
                    j += 1;
                }
            }
            out.extend_from_slice(&l[i..]);
            out.extend_from_slice(&r[j..]);
            out
        }
        List::from(sort(Vec::from(self.into_deque()), &mut le))
    }
}

#[cfg(feature = "bigint")]
impl List<Nat> {
    /// `List.range n` = `[0, …, n-1]`.
    pub fn range(n: &Nat) -> List<Nat> {
        let n = n.to_u64().expect("leanto: length out of range");
        (0..n).map(Nat::from).collect()
    }

    pub fn sum(&self) -> Nat {
        self.iter().fold(Nat::ZERO, |a, b| a + b)
    }
}

#[cfg(feature = "bigint")]
impl List<Int> {
    pub fn sum(&self) -> Int {
        self.iter().fold(Int::ZERO, |a, b| a + b)
    }
}

// ---------------------------------------------------------------------------
// Recursive fields and deep values (docs/limitations.md, "Deep values")
//
// Lean frees, compares and encodes values of any depth without running out
// of stack. Here every traversal that follows a recursive field (`Rec`) or
// goes into a list (`List`) counts the levels it is in. The outermost such
// call on a thread is the driver; a call `DEEP_SEGMENT` levels below it does
// not descend, and the driver continues from there in a loop, so the host's
// stack holds at most `DEEP_SEGMENT` levels at a time whatever the depth:
// - drop: the deeper value (owned) is dropped later by the driver;
// - `==`: the deeper pair is compared later (`==` is the conjunction of all
//   its comparisons, so the order does not change the answer);
// - `cmp`, `partial_cmp`, `Debug` and the JSON codecs: the pass is given
//   up, the driver computes the deeper part first (in a pass of its own,
//   remembering the result by address), then runs the pass again, which
//   finds the result; each level is visited at most twice. Text printed or
//   encoded for a deeper part is spliced in by the driver.
// - `Hash`: levels past `DEEP_SEGMENT` are not hashed (equal values still
//   hash equally, which is all `Hash` promises).
// Deferred work refers to the parts by address. They are borrowed by the
// driver's arguments for as long as it runs (the encoder keeps a clone of
// what it defers, since codecs can encode temporary values); the trait impls
// that call hand-written Lean instances, which can build temporary values in
// the middle of a traversal, run `isolated`, with drivers of their own.

/// How many recursive fields and nested lists a traversal (drop, `==`,
/// `Ord`, `Hash`, `Debug`, the JSON codecs) enters on the host's stack
/// before it continues from a loop (above).
pub const DEEP_SEGMENT: usize = 64;

type Addr = usize;
type CmpAt = unsafe fn(Addr, Addr) -> Option<std::cmp::Ordering>;
type DropAt = unsafe fn(*const ());
type EqAt = unsafe fn(Addr, Addr) -> bool;
type FmtAt = unsafe fn(Addr, bool) -> Result<String, fmt::Error>;
type EncLater = Box<dyn Fn(&mut String)>;
type DecLater = Box<dyn Fn() -> Result<Box<dyn std::any::Any>, DecodeError>>;

/// A pass that gives up when it reaches a part it needs first (`need`);
/// `memo`: the parts computed so far, by address.
struct Pass<K, F, V> {
    depth: usize,
    need: Option<(K, F)>,
    memo: std::collections::HashMap<K, V>,
}

impl<K, F, V> Default for Pass<K, F, V> {
    fn default() -> Self {
        Pass { depth: 0, need: None, memo: std::collections::HashMap::new() }
    }
}

#[derive(Default)]
struct Deep {
    drop_depth: usize,
    drop_later: Vec<(*const (), DropAt)>,
    eq_depth: usize,
    eq_later: Vec<(Addr, Addr, EqAt)>,
    hash_depth: usize,
    cmp: Pass<(Addr, Addr, Addr), CmpAt, Option<std::cmp::Ordering>>,
    fmt: Pass<(Addr, Addr), FmtAt, usize>,
    enc: Pass<(Addr, std::any::TypeId), EncLater, (usize, EncLater)>,
    dec: Pass<(Addr, std::any::TypeId), DecLater, Box<dyn std::any::Any>>,
    /// Text of the deeper parts (`fmt`, `enc`), spliced in where the pass
    /// wrote `marker(i)`.
    pieces: Vec<String>,
}

thread_local! {
    static DEEP: RefCell<Deep> = RefCell::new(Deep::default());
}

/// `f` on this thread's traversal state; `None` while the thread exits (its
/// thread-locals are gone: traversals then just recurse).
fn with_deep<R>(f: impl FnOnce(&mut Deep) -> R) -> Option<R> {
    DEEP.try_with(|d| f(&mut d.borrow_mut())).ok()
}

/// Runs `f` with traversals of its own: the trait impls calling hand-written
/// Lean instances use it, since an instance can build temporary values in
/// the middle of a traversal.
pub fn isolated<R>(f: impl FnOnce() -> R) -> R {
    struct Restore(Option<Deep>);
    impl Drop for Restore {
        fn drop(&mut self) {
            if let Some(s) = self.0.take() {
                // the inner state is empty again, unless a panic left some:
                // drop it outside the borrow
                let inner = with_deep(|d| std::mem::replace(d, s));
                drop(inner);
            }
        }
    }
    let _restore = Restore(with_deep(std::mem::take));
    f()
}

/// Resets the state of one kind of traversal when its driver returns or
/// unwinds; what it holds is dropped outside the state's borrow.
struct EndDriver(fn(&mut Deep) -> Box<dyn std::any::Any>);

impl Drop for EndDriver {
    fn drop(&mut self) {
        let left = with_deep(self.0);
        drop(left);
    }
}

unsafe fn drop_at<T>(p: *const ()) {
    // SAFETY: `p` came from `Arc::into_raw` of an `Arc<T>` (`deep_drop`)
    drop(unsafe { Arc::from_raw(p as *const T) })
}

/// Drops one reference to a recursive field's or a list's value; the last
/// reference drops the value from a loop past `DEEP_SEGMENT` levels.
fn deep_drop<T>(a: Arc<T>) {
    // shared: only a count goes down (if another thread drops it meanwhile,
    // the value's fields come back here on that thread)
    if Arc::strong_count(&a) != 1 {
        return;
    }
    let Some(level) = with_deep(|d| d.drop_depth) else { return };
    if level >= DEEP_SEGMENT {
        let p = Arc::into_raw(a) as *const ();
        with_deep(|d| d.drop_later.push((p, drop_at::<T>)));
        return;
    }
    with_deep(|d| d.drop_depth = level + 1);
    if level > 0 {
        drop(a);
        with_deep(|d| d.drop_depth = level);
        return;
    }
    // the driver; a panic (only a host value's own `Drop` can panic) leaks
    // what is left rather than dropping it after its owner
    let _end = EndDriver(|d| {
        d.drop_depth = 0;
        d.drop_later.clear();
        Box::new(())
    });
    drop(a);
    while let Some((p, f)) = with_deep(|d| {
        d.drop_depth = 1;
        d.drop_later.pop()
    })
    .flatten()
    {
        // SAFETY: each entry is a reference `deep_drop` took over
        unsafe { f(p) }
    }
}

unsafe fn eq_at<T: PartialEq>(a: Addr, b: Addr) -> bool {
    // SAFETY: borrowed by the driver's arguments (above)
    unsafe { *(a as *const T) == *(b as *const T) }
}

/// `a == b`, `DEEP_SEGMENT` levels at a time.
fn deep_eq<T: PartialEq>(a: &T, b: &T) -> bool {
    let Some(level) = with_deep(|d| d.eq_depth) else { return a == b };
    let (pa, pb) = (a as *const T as Addr, b as *const T as Addr);
    if level >= DEEP_SEGMENT {
        with_deep(|d| d.eq_later.push((pa, pb, eq_at::<T>)));
        return true;
    }
    with_deep(|d| d.eq_depth = level + 1);
    if level > 0 {
        let r = a == b;
        with_deep(|d| d.eq_depth = level);
        return r;
    }
    let _end = EndDriver(|d| {
        d.eq_depth = 0;
        d.eq_later.clear();
        Box::new(())
    });
    let mut r = a == b;
    while r {
        let Some((x, y, f)) = with_deep(|d| {
            d.eq_depth = 1;
            d.eq_later.pop()
        })
        .flatten() else {
            break;
        };
        // SAFETY: as in `eq_at`
        r = unsafe { f(x, y) };
    }
    r
}

/// Hashes `v`, down to `DEEP_SEGMENT` levels (deeper levels are left out).
fn deep_hash<T: std::hash::Hash, H: std::hash::Hasher>(v: &T, state: &mut H) {
    let Some(level) = with_deep(|d| d.hash_depth) else { return v.hash(state) };
    if level >= DEEP_SEGMENT {
        return;
    }
    with_deep(|d| d.hash_depth = level + 1);
    struct Back(usize);
    impl Drop for Back {
        fn drop(&mut self) {
            with_deep(|d| d.hash_depth = self.0);
        }
    }
    let _back = Back(level);
    v.hash(state)
}

unsafe fn cmp_at<T: Ord>(a: Addr, b: Addr) -> Option<std::cmp::Ordering> {
    // SAFETY: borrowed by the driver's arguments (above)
    unsafe { Some((*(a as *const T)).cmp(&*(b as *const T))) }
}

unsafe fn partial_cmp_at<T: PartialOrd>(a: Addr, b: Addr) -> Option<std::cmp::Ordering> {
    // SAFETY: borrowed by the driver's arguments (above)
    unsafe { (*(a as *const T)).partial_cmp(&*(b as *const T)) }
}

fn deep_cmp<T: Ord>(a: &T, b: &T) -> std::cmp::Ordering {
    // `cmp_at` always gives `Some`
    deep_order(a, b, cmp_at::<T>).unwrap_or(std::cmp::Ordering::Equal)
}

fn deep_partial_cmp<T: PartialOrd>(a: &T, b: &T) -> Option<std::cmp::Ordering> {
    deep_order(a, b, partial_cmp_at::<T>)
}

/// `f` (`cmp` or `partial_cmp`) of `a` and `b`, by passes of at most
/// `DEEP_SEGMENT` levels.
fn deep_order<T>(a: &T, b: &T, f: CmpAt) -> Option<std::cmp::Ordering> {
    let key = (a as *const T as Addr, b as *const T as Addr, f as Addr);
    // SAFETY (calls of `f`): as in `cmp_at`
    let Some(level) = with_deep(|d| d.cmp.depth) else { return unsafe { f(key.0, key.1) } };
    if level >= DEEP_SEGMENT {
        return with_deep(|d| match d.cmp.memo.get(&key) {
            Some(r) => *r,
            None => {
                d.cmp.need.get_or_insert((key, f));
                // ends a lexicographic comparison early; the pass is redone
                Some(std::cmp::Ordering::Less)
            }
        })
        .flatten();
    }
    with_deep(|d| d.cmp.depth = level + 1);
    if level > 0 {
        let r = unsafe { f(key.0, key.1) };
        with_deep(|d| d.cmp.depth = level);
        return r;
    }
    let _end = EndDriver(|d| {
        d.cmp.depth = 0;
        d.cmp.need = None;
        Box::new(std::mem::take(&mut d.cmp.memo))
    });
    let mut todo: Vec<((Addr, Addr, Addr), CmpAt)> = Vec::new();
    loop {
        let (k, g) = todo.last().copied().unwrap_or((key, f));
        with_deep(|d| {
            d.cmp.depth = 1;
            d.cmp.need = None;
        });
        let r = unsafe { g(k.0, k.1) };
        match with_deep(|d| d.cmp.need.take()).flatten() {
            Some(n) => todo.push(n),
            None if todo.pop().is_none() => return r,
            None => {
                with_deep(|d| d.cmp.memo.insert(k, r));
            }
        }
    }
}

/// Where the driver splices in piece `i`. JSON text never holds `\u{1}` (the
/// encoder escapes control characters), nor does generated types' `Debug`.
fn marker(i: usize) -> String {
    format!("\u{1}{i}\u{2}")
}

/// `text` with every `marker(i)` replaced by `pieces[i]` (whose own markers
/// are replaced too). `indent`: `{:#?}` text, where the lines of a piece are
/// indented as the line it is spliced into.
fn splice(text: &str, pieces: &[String], indent: bool) -> String {
    let mut out = String::with_capacity(text.len() + pieces.iter().map(String::len).sum::<usize>());
    let mut todo: Vec<(&str, usize)> = vec![(text, 0)];
    let push = |out: &mut String, s: &str, pad: usize| {
        if pad == 0 {
            out.push_str(s);
            return;
        }
        for (i, line) in s.split('\n').enumerate() {
            if i > 0 {
                out.push('\n');
                out.extend(std::iter::repeat_n(' ', pad));
            }
            out.push_str(line);
        }
    };
    while let Some((rest, pad)) = todo.pop() {
        let Some(i) = rest.find('\u{1}') else {
            push(&mut out, rest, pad);
            continue;
        };
        push(&mut out, &rest[..i], pad);
        let end = i + rest[i..].find('\u{2}').unwrap_or(rest.len() - i);
        let piece = rest[i + 1..end].parse::<usize>().ok().and_then(|p| pieces.get(p));
        let inner = if indent {
            let line = &out[out.rfind('\n').map_or(0, |p| p + 1)..];
            line.len() - line.trim_start_matches(' ').len()
        } else {
            0
        };
        todo.push((rest.get(end + 1..).unwrap_or(""), pad));
        if let Some(p) = piece {
            todo.push((p, inner));
        }
    }
    out
}

unsafe fn fmt_at<T: fmt::Debug>(a: Addr, alternate: bool) -> Result<String, fmt::Error> {
    // SAFETY: borrowed by the driver's argument (above)
    let v = unsafe { &*(a as *const T) };
    let mut s = String::new();
    if alternate {
        fmt::write(&mut s, format_args!("{v:#?}"))?;
    } else {
        fmt::write(&mut s, format_args!("{v:?}"))?;
    }
    Ok(s)
}

/// `Debug` of `v`, by passes of at most `DEEP_SEGMENT` levels: what `derive`
/// would print, `{:#?}` included.
fn deep_fmt<T: fmt::Debug>(v: &T, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let g: FmtAt = fmt_at::<T>;
    let key = (v as *const T as Addr, g as Addr);
    let Some(level) = with_deep(|d| d.fmt.depth) else { return v.fmt(f) };
    if level >= DEEP_SEGMENT {
        let piece = with_deep(|d| match d.fmt.memo.get(&key) {
            Some(&i) => Some(i),
            None => {
                d.fmt.need.get_or_insert((key, g));
                None
            }
        })
        .flatten();
        // without the piece the pass is redone
        return piece.map_or(Err(fmt::Error), |i| f.write_str(&marker(i)));
    }
    with_deep(|d| d.fmt.depth = level + 1);
    if level > 0 {
        let r = v.fmt(f);
        with_deep(|d| d.fmt.depth = level);
        return r;
    }
    let _end = EndDriver(|d| {
        d.fmt.depth = 0;
        d.fmt.need = None;
        d.fmt.memo.clear();
        Box::new(std::mem::take(&mut d.pieces))
    });
    let alternate = f.alternate();
    let mut todo: Vec<((Addr, Addr), FmtAt)> = Vec::new();
    let text = loop {
        let (k, h) = todo.last().copied().unwrap_or((key, g));
        with_deep(|d| {
            d.fmt.depth = 1;
            d.fmt.need = None;
        });
        // SAFETY: as in `fmt_at`
        let r = unsafe { h(k.0, alternate) };
        match (with_deep(|d| d.fmt.need.take()).flatten(), r) {
            (Some(n), _) => todo.push(n),
            (None, Err(e)) => return Err(e),
            (None, Ok(s)) => {
                if todo.pop().is_none() {
                    break s;
                }
                with_deep(|d| {
                    d.fmt.memo.insert(k, d.pieces.len());
                    d.pieces.push(s);
                });
            }
        }
    };
    let pieces = with_deep(|d| std::mem::take(&mut d.pieces)).unwrap_or_default();
    if pieces.is_empty() {
        return f.write_str(&text);
    }
    f.write_str(&splice(&text, &pieces, alternate))
}

/// Encodes `v` (a recursive field's or a list's value, at address `addr`)
/// with `enc`, by passes of at most `DEEP_SEGMENT` levels.
fn deep_encode<L: Clone + 'static>(v: &L, addr: Addr, enc: &Encoder<L>, out: &mut String) {
    let key = (addr, std::any::TypeId::of::<L>());
    let Some(level) = with_deep(|d| d.enc.depth) else { return enc(v, out) };
    if level >= DEEP_SEGMENT {
        let piece = with_deep(|d| match d.enc.memo.get(&key) {
            Some(&(i, _)) => Some(i),
            None => {
                if d.enc.need.is_none() {
                    let (v, enc) = (v.clone(), enc.clone());
                    d.enc.need = Some((key, Box::new(move |o: &mut String| enc(&v, o))));
                }
                None
            }
        })
        .flatten();
        // without the piece the pass is redone
        if let Some(i) = piece {
            out.push_str(&marker(i));
        }
        return;
    }
    with_deep(|d| d.enc.depth = level + 1);
    if level > 0 {
        enc(v, out);
        with_deep(|d| d.enc.depth = level);
        return;
    }
    let _end = EndDriver(|d| {
        d.enc.depth = 0;
        Box::new((d.enc.need.take(), std::mem::take(&mut d.enc.memo), std::mem::take(&mut d.pieces)))
    });
    let start = out.len();
    let mut todo: Vec<((Addr, std::any::TypeId), EncLater)> = Vec::new();
    loop {
        with_deep(|d| d.enc.depth = 1);
        let mut s = String::new();
        match todo.last() {
            None => enc(v, out),
            Some((_, later)) => later(&mut s),
        }
        match with_deep(|d| d.enc.need.take()).flatten() {
            Some(n) => {
                if todo.is_empty() {
                    out.truncate(start);
                }
                todo.push(n);
            }
            None => {
                let Some((k, later)) = todo.pop() else { break };
                with_deep(|d| {
                    d.enc.memo.insert(k, (d.pieces.len(), later));
                    d.pieces.push(s);
                });
            }
        }
    }
    let pieces = with_deep(|d| std::mem::take(&mut d.pieces)).unwrap_or_default();
    if !pieces.is_empty() {
        let text = out.split_off(start);
        out.push_str(&splice(&text, &pieces, false));
    }
}

/// Decodes a recursive field's or a list's value with `dec`, by passes of at
/// most `DEEP_SEGMENT` levels.
fn deep_decode<L: Clone + 'static>(j: &JsonValue, path: &Path<'_>, dec: &Decoder<L>) -> Result<L, DecodeError> {
    let key = (j as *const JsonValue as Addr, std::any::TypeId::of::<L>());
    let Some(level) = with_deep(|d| d.dec.depth) else { return dec(j, path) };
    // what a pass that needs a deeper part first returns (it is redone)
    let redo = || DecodeError { path: String::new(), message: String::new() };
    if level >= DEEP_SEGMENT {
        return with_deep(|d| match d.dec.memo.get(&key).and_then(|v| v.downcast_ref::<L>()) {
            Some(v) => Ok(v.clone()),
            None => {
                if d.dec.need.is_none() {
                    let (dec, path) = (dec.clone(), path.keep());
                    let at = key.0;
                    let later: DecLater = Box::new(move || {
                        // SAFETY: borrowed by the driver's argument (above)
                        let j = unsafe { &*(at as *const JsonValue) };
                        dec(j, &Path::Kept(&path)).map(|v| Box::new(v) as Box<dyn std::any::Any>)
                    });
                    d.dec.need = Some((key, later));
                }
                Err(redo())
            }
        })
        .unwrap_or_else(|| Err(redo()));
    }
    with_deep(|d| d.dec.depth = level + 1);
    if level > 0 {
        let r = dec(j, path);
        with_deep(|d| d.dec.depth = level);
        return r;
    }
    let _end = EndDriver(|d| {
        d.dec.depth = 0;
        Box::new((d.dec.need.take(), std::mem::take(&mut d.dec.memo)))
    });
    let mut todo: Vec<((Addr, std::any::TypeId), DecLater)> = Vec::new();
    loop {
        with_deep(|d| d.dec.depth = 1);
        let r = match todo.last() {
            None => dec(j, path).map(|v| Box::new(v) as Box<dyn std::any::Any>),
            Some((_, later)) => later(),
        };
        match (with_deep(|d| d.dec.need.take()).flatten(), r) {
            (Some(n), _) => todo.push(n),
            (None, Err(e)) => return Err(e),
            (None, Ok(v)) => {
                let Some((k, _)) = todo.pop() else {
                    return match v.downcast::<L>() {
                        Ok(v) => Ok(*v),
                        Err(_) => Err(redo()),
                    };
                };
                with_deep(|d| d.dec.memo.insert(k, v));
            }
        }
    }
}

/// A field of a recursive type that holds the type itself (`next : Chain`,
/// `next : Option Chain`): a shared, immutable value, as Lean's. Cloning
/// one is a reference count; reading goes through `Deref`; build one with
/// `Rec::new(v)` or `v.into()`.
///
/// Values can be as deep as memory allows, as in Lean: dropping, `==`,
/// `Ord`, `Hash`, `Debug` and the JSON codecs go at most [`DEEP_SEGMENT`]
/// recursive fields deep on the host's stack at a time.
pub struct Rec<T>(ManuallyDrop<Arc<T>>);

impl<T> Rec<T> {
    pub fn new(v: T) -> Rec<T> {
        Rec(ManuallyDrop::new(Arc::new(v)))
    }

    /// The value: moved out if this is its only reference, else cloned.
    pub fn unwrap_or_clone(r: Rec<T>) -> T
    where
        T: Clone,
    {
        let mut me = ManuallyDrop::new(r);
        // SAFETY: `me` is never used or dropped again
        Arc::unwrap_or_clone(unsafe { ManuallyDrop::take(&mut me.0) })
    }

    /// Whether `a` and `b` are the same value in memory (not `==`).
    pub fn ptr_eq(a: &Rec<T>, b: &Rec<T>) -> bool {
        Arc::ptr_eq(&a.0, &b.0)
    }

    fn addr(&self) -> Addr {
        Arc::as_ptr(&self.0) as Addr
    }
}

impl<T> Drop for Rec<T> {
    fn drop(&mut self) {
        // SAFETY: `self.0` is not used again
        deep_drop(unsafe { ManuallyDrop::take(&mut self.0) });
    }
}

impl<T> Clone for Rec<T> {
    fn clone(&self) -> Rec<T> {
        Rec(ManuallyDrop::new(Arc::clone(&self.0)))
    }
}

impl<T> Deref for Rec<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T> From<T> for Rec<T> {
    fn from(v: T) -> Rec<T> {
        Rec::new(v)
    }
}

impl<T: PartialEq> PartialEq for Rec<T> {
    fn eq(&self, other: &Rec<T>) -> bool {
        deep_eq::<T>(self, other)
    }
}

impl<T: Eq> Eq for Rec<T> {}

impl<T: PartialOrd> PartialOrd for Rec<T> {
    fn partial_cmp(&self, other: &Rec<T>) -> Option<std::cmp::Ordering> {
        deep_partial_cmp::<T>(self, other)
    }
}

impl<T: Ord> Ord for Rec<T> {
    fn cmp(&self, other: &Rec<T>) -> std::cmp::Ordering {
        deep_cmp::<T>(self, other)
    }
}

impl<T: std::hash::Hash> std::hash::Hash for Rec<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        deep_hash::<T, H>(self, state)
    }
}

impl<T: fmt::Debug> fmt::Debug for Rec<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        deep_fmt::<T>(self, f)
    }
}

// ---------------------------------------------------------------------------
// Map

/// `Std.HashMap` with keys of a builtin type. Lean's iteration order is
/// unspecified and leanto exports no map iteration, so this is an ordered
/// map, which gives `Map` value equality and `Hash`. Every update returns a
/// new map, done in place when this one is not shared.
pub struct Map<K, V>(Arc<BTreeMap<K, V>>);

impl<K, V> Map<K, V> {
    pub fn new() -> Map<K, V> {
        Map(Arc::new(BTreeMap::new()))
    }

    #[cfg(feature = "bigint")]
    pub fn size(&self) -> Nat {
        Nat::from_usize(self.0.len())
    }
}

impl<K, V> Default for Map<K, V> {
    fn default() -> Map<K, V> {
        Map::new()
    }
}

impl<K, V> Clone for Map<K, V> {
    fn clone(&self) -> Map<K, V> {
        Map(Arc::clone(&self.0))
    }
}

impl<K, V> Deref for Map<K, V> {
    type Target = BTreeMap<K, V>;
    fn deref(&self) -> &BTreeMap<K, V> {
        &self.0
    }
}

impl<K: PartialEq, V: PartialEq> PartialEq for Map<K, V> {
    fn eq(&self, other: &Map<K, V>) -> bool {
        self.0 == other.0
    }
}

impl<K: Eq, V: Eq> Eq for Map<K, V> {}

impl<K: PartialOrd, V: PartialOrd> PartialOrd for Map<K, V> {
    fn partial_cmp(&self, other: &Map<K, V>) -> Option<std::cmp::Ordering> {
        self.0.partial_cmp(&other.0)
    }
}

impl<K: Ord, V: Ord> Ord for Map<K, V> {
    fn cmp(&self, other: &Map<K, V>) -> std::cmp::Ordering {
        self.0.cmp(&other.0)
    }
}

impl<K: std::hash::Hash, V: std::hash::Hash> std::hash::Hash for Map<K, V> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state)
    }
}

impl<K: fmt::Debug, V: fmt::Debug> fmt::Debug for Map<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.0.iter()).finish()
    }
}

impl<K: Ord, V> FromIterator<(K, V)> for Map<K, V> {
    fn from_iter<It: IntoIterator<Item = (K, V)>>(it: It) -> Map<K, V> {
        Map(Arc::new(it.into_iter().collect()))
    }
}

impl<K: Ord + Clone, V: Clone> Map<K, V> {
    pub fn insert(mut self, k: K, v: V) -> Map<K, V> {
        Arc::make_mut(&mut self.0).insert(k, v);
        self
    }

    pub fn insert_if_new(self, k: K, v: V) -> Map<K, V> {
        if self.contains_key(&k) {
            self
        } else {
            self.insert(k, v)
        }
    }

    pub fn erase(mut self, k: &K) -> Map<K, V> {
        if self.contains_key(k) {
            Arc::make_mut(&mut self.0).remove(k);
        }
        self
    }

    /// `m[k]?`.
    pub fn get_opt(&self, k: &K) -> Option<V> {
        self.0.get(k).cloned()
    }

    /// `m.getD k d`.
    pub fn get_d(&self, k: &K, d: V) -> V {
        self.get_opt(k).unwrap_or(d)
    }

    /// `m[k]` with a proof that `k` is present.
    pub fn at(&self, k: &K) -> V {
        self.get_opt(k).expect("leanto: key present")
    }

    /// `m.alter k f`. On a map nothing else holds, the value is taken out
    /// and passed to `f` as the only reference to it, so an array inside
    /// the map updates in place, as in Lean. The stored key stays, as
    /// `BTreeMap::insert` keeps it.
    pub fn alter(mut self, k: K, f: impl FnOnce(Option<V>) -> Option<V>) -> Map<K, V> {
        if let Some(m) = Arc::get_mut(&mut self.0) {
            let (k, old) = match m.remove_entry(&k) {
                Some((k0, v)) => (k0, Some(v)),
                None => (k, None),
            };
            if let Some(v) = f(old) {
                m.insert(k, v);
            }
            return self;
        }
        match f(self.get_opt(&k)) {
            Some(v) => self.insert(k, v),
            None => self.erase(&k),
        }
    }

    /// `m.modify k f`: in place on a map nothing else holds (see `alter`).
    pub fn modify(mut self, k: K, f: impl FnOnce(V) -> V) -> Map<K, V> {
        if let Some(m) = Arc::get_mut(&mut self.0) {
            if let Some((k0, v)) = m.remove_entry(&k) {
                m.insert(k0, f(v));
            }
            return self;
        }
        match self.get_opt(&k) {
            Some(v) => self.insert(k, f(v)),
            None => self,
        }
    }

    /// `m₁ ∪ m₂`: on a key in both, the value from `o`.
    pub fn union(mut self, o: &Map<K, V>) -> Map<K, V> {
        if !o.is_empty() {
            let m = Arc::make_mut(&mut self.0);
            for (k, v) in o.iter() {
                m.insert(k.clone(), v.clone());
            }
        }
        self
    }

    /// `m₁ ∩ m₂`: the entries of `self` whose key is in `o`.
    pub fn inter(self, o: &Map<K, V>) -> Map<K, V> {
        self.filter(|k, _| o.contains_key(k))
    }

    /// `m₁ \ m₂`: the entries of `self` whose key is not in `o`.
    pub fn diff(self, o: &Map<K, V>) -> Map<K, V> {
        self.filter(|k, _| !o.contains_key(k))
    }

    /// `m.filter f`.
    /// The predicate runs once per entry (a Lean closure may panic, which
    /// prints a message each time).
    pub fn filter(mut self, mut f: impl FnMut(&K, &V) -> bool) -> Map<K, V> {
        let drop: Vec<K> = self.iter().filter(|(k, v)| !f(k, v)).map(|(k, _)| k.clone()).collect();
        if drop.is_empty() {
            return self;
        }
        let m = Arc::make_mut(&mut self.0);
        for k in &drop {
            m.remove(k);
        }
        self
    }

    /// `m.all f`.
    pub fn all(&self, mut f: impl FnMut(&K, &V) -> bool) -> bool {
        self.iter().all(|(k, v)| f(k, v))
    }

    /// `m.any f`.
    pub fn any(&self, mut f: impl FnMut(&K, &V) -> bool) -> bool {
        self.iter().any(|(k, v)| f(k, v))
    }

    /// The keys (in key order): only used where Lean's order cannot matter.
    pub fn key_list(&self) -> List<K> {
        self.keys().cloned().collect()
    }

    /// The entries (see `key_list`).
    pub fn to_list(&self) -> List<(K, V)> {
        self.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
    }

    /// The values (see `key_list`).
    pub fn value_list(&self) -> List<V> {
        self.values().cloned().collect()
    }

    /// `m.insertMany kvs` (and `HashMap.ofList`): on a repeated key, the last value.
    pub fn insert_many(mut self, kvs: List<(K, V)>) -> Map<K, V> {
        if !kvs.is_empty() {
            let m = Arc::make_mut(&mut self.0);
            for (k, v) in kvs.into_iter() {
                m.insert(k, v);
            }
        }
        self
    }
}

/// `Std.HashSet α` is a `Map<α, ()>`.
impl<K: Ord + Clone> Map<K, ()> {
    /// `s.filter p`.
    pub fn set_filter(self, mut p: impl FnMut(&K) -> bool) -> Map<K, ()> {
        self.filter(|k, _| p(k))
    }

    /// `s.all p`.
    pub fn set_all(&self, p: impl FnMut(&K) -> bool) -> bool {
        self.keys().all(p)
    }

    /// `s.any p`.
    pub fn set_any(&self, p: impl FnMut(&K) -> bool) -> bool {
        self.keys().any(p)
    }

    /// `s.insertMany xs` (and `HashSet.ofList`).
    pub fn set_insert_many(mut self, xs: List<K>) -> Map<K, ()> {
        if !xs.is_empty() {
            let m = Arc::make_mut(&mut self.0);
            for x in xs.into_iter() {
                m.insert(x, ());
            }
        }
        self
    }
}

// `Leanto.Nat53` and `Leanto.Int53` (Leanto/Bounded.lean): integers of
// magnitude at most 2^53 - 1, as u64/i64, saturating at the bound as in Lean.
// A host can pass any u64/i64, past the bound too (Lean's proof that a value
// is in range has no Rust counterpart): each operation then computes Lean's
// definition on the values as given, exactly (in 128 bits: never an
// overflow), and saturates the result as `Nat53.ofNat`/`Int53.ofInt` do, so
// every result is in range (docs/limitations.md).

/// The bound of `Nat53` and `Int53`: 2^53 - 1.
pub const MAX53: u64 = 9007199254740991;
#[cfg(feature = "bigint")]
const MAX53_I: i64 = MAX53 as i64;

/// `Int53.ofInt` on an exact result.
fn sat53(x: i128) -> i64 {
    x.clamp(-(MAX53 as i128), MAX53 as i128) as i64
}

/// `Nat53.ofNat` on an exact result.
fn satn53(x: u128) -> u64 {
    x.min(MAX53 as u128) as u64
}

/// `Nat53.ofNat`: `n`, or the bound.
#[cfg(feature = "bigint")]
pub fn n53_of_nat(n: &Nat) -> u64 {
    n.to_u64().map_or(MAX53, |v| v.min(MAX53))
}

/// `Int53.ofInt`: `n`, clamped to ±the bound.
#[cfg(feature = "bigint")]
pub fn i53_of_int(n: &Int) -> i64 {
    match n.to_i64() {
        Some(v) => sat53(v as i128),
        None if *n > 0i64 => MAX53_I,
        None => -MAX53_I,
    }
}

pub fn add_n53(a: u64, b: u64) -> u64 {
    satn53(a as u128 + b as u128)
}

/// Truncated at zero, as on `Nat`.
pub fn sub_n53(a: u64, b: u64) -> u64 {
    a.saturating_sub(b).min(MAX53)
}

pub fn mul_n53(a: u64, b: u64) -> u64 {
    satn53(a as u128 * b as u128)
}

/// By zero gives zero.
pub fn div_n53(a: u64, b: u64) -> u64 {
    a.checked_div(b).unwrap_or(0).min(MAX53)
}

/// By zero gives `a`.
pub fn mod_n53(a: u64, b: u64) -> u64 {
    a.checked_rem(b).unwrap_or(a).min(MAX53)
}

pub fn add_i53(a: i64, b: i64) -> i64 {
    sat53(a as i128 + b as i128)
}

pub fn sub_i53(a: i64, b: i64) -> i64 {
    sat53(a as i128 - b as i128)
}

pub fn mul_i53(a: i64, b: i64) -> i64 {
    sat53(a as i128 * b as i128)
}

pub fn neg_i53(a: i64) -> i64 {
    sat53(-(a as i128))
}

/// Euclidean, as `Int`'s `/`; by zero gives zero.
pub fn div_i53(a: i64, b: i64) -> i64 {
    if b == 0 { 0 } else { sat53((a as i128).div_euclid(b as i128)) }
}

/// Euclidean (never negative), as `Int`'s `%`; by zero gives `a`.
pub fn mod_i53(a: i64, b: i64) -> i64 {
    if b == 0 { sat53(a as i128) } else { sat53((a as i128).rem_euclid(b as i128)) }
}

/// `Nat53.toInt53`.
pub fn n53_to_i53(a: u64) -> i64 {
    a.min(MAX53) as i64
}

/// `Int53.toNat53`: negatives are zero.
pub fn i53_to_n53(a: i64) -> u64 {
    (a.max(0) as u64).min(MAX53)
}

// ---------------------------------------------------------------------------
// JSON codecs (docs/design.md §3.5): the encoding of the TypeScript codecs and
// of Lean's `Leanto.EncodeJson`, character for character. Generated code has a
// `<type>_codec()` per type (taking its parameters' codecs if generic); hosts
// call `encode`/`decode` on it, or `to_json`/`from_json` on a value. No
// dependency: the parser below is enough for this encoding.

/// A parsed JSON value. Strings keep their UTF-16 units, so that a lone
/// surrogate (`"\ud800"`) can be reported as such rather than lost.
#[derive(Clone, Debug, PartialEq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    /// The number as written.
    Number(String),
    Str(Vec<u16>),
    Array(Vec<JsonValue>),
    /// Members in order; a repeated key's last value wins, as in `JSON.parse`.
    Object(Vec<(String, JsonValue)>),
}

/// Dropped from a loop: deeply nested JSON does not use the host's stack.
impl Drop for JsonValue {
    fn drop(&mut self) {
        // moves `v`'s members to `todo` when one of them holds more
        fn nested(v: &mut JsonValue, todo: &mut Vec<JsonValue>) {
            if !v.is_nested() {
                return;
            }
            match v {
                JsonValue::Array(xs) => todo.append(xs),
                JsonValue::Object(kvs) => todo.extend(std::mem::take(kvs).into_iter().map(|(_, v)| v)),
                _ => {}
            }
        }
        if !self.is_nested() {
            return;
        }
        let mut todo = Vec::new();
        nested(self, &mut todo);
        while let Some(mut v) = todo.pop() {
            nested(&mut v, &mut todo);
        }
    }
}

impl JsonValue {
    /// An array or object holding a non-empty array or object.
    fn is_nested(&self) -> bool {
        let holds = |v: &JsonValue| match v {
            JsonValue::Array(xs) => !xs.is_empty(),
            JsonValue::Object(kvs) => !kvs.is_empty(),
            _ => false,
        };
        match self {
            JsonValue::Array(xs) => xs.iter().any(holds),
            JsonValue::Object(kvs) => kvs.iter().any(|(_, v)| holds(v)),
            _ => false,
        }
    }
}

/// Malformed JSON given to a decoder: the JSON path of the first malformed
/// value (`$.items[2].qty`) and what was wrong with it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodeError {
    pub path: String,
    pub message: String,
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.path, self.message)
    }
}

impl std::error::Error for DecodeError {}

fn decode_error<T>(path: &Path<'_>, message: String) -> Result<T, DecodeError> {
    Err(DecodeError { path: path.to_string(), message })
}

/// Formerly how deep arrays and objects could nest in JSON text given to a
/// decoder. Parsing and decoding no longer use the host's stack per level
/// (`DEEP_SEGMENT`), so JSON nests as deep as its length allows, as in Lean,
/// and `to_json` never writes what `from_json` refuses: deep input costs
/// memory in proportion to its length, as wide input does.
#[deprecated(note = "JSON nesting is no longer limited (docs/limitations.md, \"Deep values\")")]
pub const MAX_JSON_DEPTH: usize = usize::MAX;

/// Parse JSON text.
pub fn parse_json(text: &str) -> Result<JsonValue, DecodeError> {
    let mut p = JsonParser { s: text.as_bytes(), i: 0 };
    p.ws();
    let v = p.value()?;
    p.ws();
    if p.i != p.s.len() {
        return p.fail("trailing input");
    }
    Ok(v)
}

struct JsonParser<'a> {
    s: &'a [u8],
    i: usize,
}

/// An array or object being parsed (`JsonParser::value`): its members so
/// far, and an object's keys and the key of the value being parsed.
enum Open {
    Array(Vec<JsonValue>),
    Object(Vec<(String, JsonValue)>, std::collections::HashSet<String>, String),
}

impl JsonParser<'_> {
    fn fail<T>(&self, what: &str) -> Result<T, DecodeError> {
        decode_error(&Path::Text("$"), format!("not JSON: {what} at byte {}", self.i))
    }

    fn ws(&mut self) {
        while self.i < self.s.len() && matches!(self.s[self.i], b' ' | b'\t' | b'\n' | b'\r') {
            self.i += 1;
        }
    }

    fn lit(&mut self, word: &str, v: JsonValue) -> Result<JsonValue, DecodeError> {
        if self.s[self.i..].starts_with(word.as_bytes()) {
            self.i += word.len();
            Ok(v)
        } else {
            self.fail("unexpected character")
        }
    }

    /// A value, from a loop rather than recursion: nesting costs memory,
    /// never the host's stack.
    fn value(&mut self) -> Result<JsonValue, DecodeError> {
        let mut open: Vec<Open> = Vec::new();
        loop {
            // a value starts here
            let mut v = match self.s.get(self.i) {
                None => return self.fail("unexpected end"),
                Some(b'n') => self.lit("null", JsonValue::Null)?,
                Some(b't') => self.lit("true", JsonValue::Bool(true))?,
                Some(b'f') => self.lit("false", JsonValue::Bool(false))?,
                Some(b'"') => JsonValue::Str(self.string()?),
                Some(b'[') => {
                    self.i += 1;
                    self.ws();
                    if self.s.get(self.i) == Some(&b']') {
                        self.i += 1;
                        JsonValue::Array(Vec::new())
                    } else {
                        open.push(Open::Array(Vec::new()));
                        continue;
                    }
                }
                Some(b'{') => {
                    self.i += 1;
                    self.ws();
                    if self.s.get(self.i) == Some(&b'}') {
                        self.i += 1;
                        JsonValue::Object(Vec::new())
                    } else {
                        let mut seen = std::collections::HashSet::new();
                        let k = self.key(&mut seen)?;
                        open.push(Open::Object(Vec::new(), seen, k));
                        continue;
                    }
                }
                Some(_) => self.number()?,
            };
            // `v` is complete: a member of the innermost open array or
            // object, which may end here too
            loop {
                match open.last_mut() {
                    None => return Ok(v),
                    Some(Open::Array(xs)) => {
                        xs.push(v);
                        self.ws();
                        match self.s.get(self.i) {
                            Some(b',') => {
                                self.i += 1;
                                self.ws();
                                break;
                            }
                            Some(b']') => {
                                self.i += 1;
                                let Some(Open::Array(xs)) = open.pop() else { unreachable!() };
                                v = JsonValue::Array(xs);
                            }
                            _ => return self.fail("expected , or ]"),
                        }
                    }
                    Some(Open::Object(kvs, seen, k)) => {
                        kvs.push((std::mem::take(k), v));
                        self.ws();
                        match self.s.get(self.i) {
                            Some(b',') => {
                                self.i += 1;
                                self.ws();
                                *k = self.key(seen)?;
                                break;
                            }
                            Some(b'}') => {
                                self.i += 1;
                                let Some(Open::Object(kvs, ..)) = open.pop() else { unreachable!() };
                                v = JsonValue::Object(kvs);
                            }
                            _ => return self.fail("expected , or }"),
                        }
                    }
                }
            }
        }
    }

    /// An object's key and its `:`, up to the value.
    fn key(&mut self, seen: &mut std::collections::HashSet<String>) -> Result<String, DecodeError> {
        if self.s.get(self.i) != Some(&b'"') {
            return self.fail("expected a key");
        }
        let k = String::from_utf16_lossy(&self.string()?);
        // Lean's parser rejects a repeated key (docs/design.md §3.5)
        if !seen.insert(k.clone()) {
            let mut q = String::new();
            json_str(&mut q, &k);
            return decode_error(&Path::Text("$"), format!("duplicate key {q} in an object"));
        }
        self.ws();
        if self.s.get(self.i) != Some(&b':') {
            return self.fail("expected :");
        }
        self.i += 1;
        self.ws();
        Ok(k)
    }

    fn digits(&mut self) -> usize {
        let start = self.i;
        while self.i < self.s.len() && self.s[self.i].is_ascii_digit() {
            self.i += 1;
        }
        self.i - start
    }

    fn number(&mut self) -> Result<JsonValue, DecodeError> {
        let start = self.i;
        if self.s.get(self.i) == Some(&b'-') {
            self.i += 1;
        }
        match self.s.get(self.i) {
            Some(b'0') => self.i += 1,
            Some(b'1'..=b'9') => {
                self.digits();
            }
            _ => return self.fail("unexpected character"),
        }
        if self.s.get(self.i) == Some(&b'.') {
            self.i += 1;
            if self.digits() == 0 {
                return self.fail("expected a digit");
            }
        }
        if matches!(self.s.get(self.i), Some(b'e' | b'E')) {
            self.i += 1;
            if matches!(self.s.get(self.i), Some(b'+' | b'-')) {
                self.i += 1;
            }
            if self.digits() == 0 {
                return self.fail("expected a digit");
            }
        }
        let raw = std::str::from_utf8(&self.s[start..self.i]).unwrap_or("0");
        Ok(JsonValue::Number(raw.to_string()))
    }

    fn hex4(&mut self) -> Result<u16, DecodeError> {
        let h = self.s.get(self.i..self.i + 4).and_then(|b| std::str::from_utf8(b).ok());
        match h.and_then(|h| u16::from_str_radix(h, 16).ok()) {
            Some(u) => {
                self.i += 4;
                Ok(u)
            }
            None => self.fail("bad \\u escape"),
        }
    }

    fn string(&mut self) -> Result<Vec<u16>, DecodeError> {
        self.i += 1;
        let mut units = Vec::new();
        loop {
            match self.s.get(self.i) {
                None => return self.fail("unterminated string"),
                Some(b'"') => {
                    self.i += 1;
                    return Ok(units);
                }
                Some(b'\\') => {
                    self.i += 1;
                    let c = match self.s.get(self.i) {
                        Some(b'"') => b'"' as u16,
                        Some(b'\\') => b'\\' as u16,
                        Some(b'/') => b'/' as u16,
                        Some(b'b') => 8,
                        Some(b'f') => 12,
                        Some(b'n') => b'\n' as u16,
                        Some(b'r') => b'\r' as u16,
                        Some(b't') => b'\t' as u16,
                        Some(b'u') => {
                            self.i += 1;
                            units.push(self.hex4()?);
                            continue;
                        }
                        _ => return self.fail("bad escape"),
                    };
                    self.i += 1;
                    units.push(c);
                }
                Some(&b) if b < 0x20 => return self.fail("control character in a string"),
                Some(&b) if b < 0x80 => {
                    units.push(b as u16);
                    self.i += 1;
                }
                Some(&b) => {
                    // one UTF-8 character (the input is a `&str`), as UTF-16
                    // units; only its own bytes are read, so a string costs
                    // its length
                    let w = if b >= 0xF0 { 4 } else if b >= 0xE0 { 3 } else { 2 };
                    let bytes = self.s.get(self.i..self.i + w).unwrap_or(&[]);
                    let Some(ch) = std::str::from_utf8(bytes).ok().and_then(|c| c.chars().next()) else {
                        return self.fail("invalid UTF-8");
                    };
                    let mut buf = [0u16; 2];
                    units.extend_from_slice(ch.encode_utf16(&mut buf));
                    self.i += w;
                }
            }
        }
    }
}

fn json_char(out: &mut String, c: char) {
    match c {
        '"' => out.push_str("\\\""),
        '\\' => out.push_str("\\\\"),
        '\n' => out.push_str("\\n"),
        '\r' => out.push_str("\\r"),
        '\t' => out.push_str("\\t"),
        '\u{8}' => out.push_str("\\b"),
        '\u{c}' => out.push_str("\\f"),
        c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
        c => out.push(c),
    }
}

/// A JSON string literal of UTF-16 units, escaped as `JSON.stringify` and
/// Lean's `EncodeJson.str` escape it (a lone surrogate as `\udxxx`).
fn json_units(out: &mut String, units: &[u16]) {
    out.push('"');
    for r in char::decode_utf16(units.iter().copied()) {
        match r {
            Ok(c) => json_char(out, c),
            Err(e) => out.push_str(&format!("\\u{:04x}", e.unpaired_surrogate())),
        }
    }
    out.push('"');
}

/// A JSON string literal, escaped as `JSON.stringify` escapes it.
pub fn json_str(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        json_char(out, c);
    }
    out.push('"');
}

/// `"key":`, starting an object member.
pub fn json_key(out: &mut String, k: &str) {
    json_str(out, k);
    out.push(':');
}

/// How a decoder's error names a JSON value (as the TypeScript codecs do).
fn describe(j: Option<&JsonValue>) -> String {
    match j {
        None => "nothing".to_string(),
        Some(JsonValue::Null) => "null".to_string(),
        Some(JsonValue::Bool(b)) => format!("the boolean {b}"),
        Some(JsonValue::Number(n)) => {
            // as JavaScript's `String(number)` writes it
            let x: f64 = n.parse().unwrap_or(f64::NAN);
            let a = x.abs();
            if x.is_infinite() {
                format!("the number {}Infinity", if x < 0.0 { "-" } else { "" })
            } else if a >= 1e21 || (a < 1e-6 && a != 0.0) {
                let e = format!("{x:e}");
                format!("the number {}", if e.contains("e-") { e } else { e.replace('e', "e+") })
            } else if x == 0.0 {
                // `-0` too
                "the number 0".to_string()
            } else {
                // Rust's `Display`, like JavaScript, writes the shortest
                // digits that round-trip, then zeros (`1e20` is
                // `100000000000000000000`, `2^63` is `9223372036854776000`)
                format!("the number {x}")
            }
        }
        Some(JsonValue::Str(u)) => {
            let mut s = String::from("the string ");
            if u.len() > 40 {
                let mut cut = u[..40].to_vec();
                cut.extend("…".encode_utf16());
                json_units(&mut s, &cut);
            } else {
                json_units(&mut s, u);
            }
            s
        }
        Some(JsonValue::Array(_)) => "an array".to_string(),
        Some(JsonValue::Object(_)) => "an object".to_string(),
    }
}

fn expected<T>(path: &Path<'_>, what: &str, j: Option<&JsonValue>) -> Result<T, DecodeError> {
    decode_error(path, format!("expected {what}, got {}", describe(j)))
}

/// Where a decoder is in a JSON document (`$.items[2].qty`), for the
/// [`DecodeError`] it may return: a chain of keys and indices, written out
/// only when an error names it, so that decoding a value `n` levels deep
/// costs `O(n)`, not the `O(n²)` of writing every level's path.
#[derive(Clone, Copy)]
pub enum Path<'a> {
    /// The document (`$`), or a path given as text.
    Text(&'a str),
    /// A member of the object at a path.
    Key(&'a Path<'a>, &'a str),
    /// An element of the array at a path.
    Index(&'a Path<'a>, usize),
    /// A path kept beyond the decoder's borrows (`deep_decode`).
    Kept(&'a Arc<KeptPath>),
}

/// An owned [`Path`]: its last key or index, below its parent's.
pub struct KeptPath {
    up: Option<Arc<KeptPath>>,
    step: Step,
}

enum Step {
    Text(String),
    Key(String),
    Index(usize),
}

/// A step of a path, borrowed or owned.
enum StepRef<'a> {
    Text(&'a str),
    Key(&'a str),
    Index(usize),
}

impl StepRef<'_> {
    fn write(&self, out: &mut String) {
        match self {
            StepRef::Text(s) => out.push_str(s),
            StepRef::Index(i) => {
                out.push('[');
                out.push_str(&i.to_string());
                out.push(']');
            }
            StepRef::Key(key) => {
                let mut cs = key.chars();
                let ident = cs.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_' || c == '$')
                    && cs.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$');
                if ident {
                    out.push('.');
                    out.push_str(key);
                } else {
                    out.push('[');
                    json_str(out, key);
                    out.push(']');
                }
            }
        }
    }
}

impl KeptPath {
    fn step(&self) -> StepRef<'_> {
        match &self.step {
            Step::Text(s) => StepRef::Text(s),
            Step::Key(k) => StepRef::Key(k),
            Step::Index(i) => StepRef::Index(*i),
        }
    }
}

impl<'a> Path<'a> {
    /// The steps from the document down to this path, the document's first.
    fn steps(&self) -> Vec<StepRef<'a>> {
        let mut out = Vec::new();
        let mut at = *self;
        loop {
            match at {
                Path::Text(s) => {
                    out.push(StepRef::Text(s));
                    break;
                }
                Path::Key(up, k) => {
                    out.push(StepRef::Key(k));
                    at = *up;
                }
                Path::Index(up, i) => {
                    out.push(StepRef::Index(i));
                    at = *up;
                }
                Path::Kept(k) => {
                    let mut node: &'a KeptPath = k;
                    loop {
                        out.push(node.step());
                        match &node.up {
                            Some(up) => node = up,
                            None => break,
                        }
                    }
                    break;
                }
            }
        }
        out.reverse();
        out
    }

    /// This path, owned: the steps below the nearest kept one are copied.
    fn keep(&self) -> Arc<KeptPath> {
        let mut steps = Vec::new();
        let mut at = *self;
        let mut up = loop {
            match at {
                Path::Text(s) => {
                    steps.push(Step::Text(s.to_string()));
                    break None;
                }
                Path::Key(p, k) => {
                    steps.push(Step::Key(k.to_string()));
                    at = *p;
                }
                Path::Index(p, i) => {
                    steps.push(Step::Index(i));
                    at = *p;
                }
                Path::Kept(k) => break Some(Arc::clone(k)),
            }
        };
        while let Some(step) = steps.pop() {
            up = Some(Arc::new(KeptPath { up, step }));
        }
        up.unwrap_or_else(|| Arc::new(KeptPath { up: None, step: Step::Text(String::new()) }))
    }
}

impl fmt::Display for Path<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut s = String::new();
        for step in self.steps() {
            step.write(&mut s);
        }
        f.write_str(&s)
    }
}

/// Dropped from a loop: the path of a value a million levels deep is a
/// million `KeptPath`s long.
impl Drop for KeptPath {
    fn drop(&mut self) {
        let mut up = self.up.take();
        while let Some(p) = up {
            match Arc::try_unwrap(p) {
                Ok(mut node) => up = node.up.take(),
                Err(_) => break,
            }
        }
    }
}

/// `path` extended by an object key.
pub fn key_path(path: &str, key: &str) -> String {
    let mut cs = key.chars();
    let ident = cs.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_' || c == '$')
        && cs.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$');
    if ident {
        format!("{path}.{key}")
    } else {
        let mut s = format!("{path}[");
        json_str(&mut s, key);
        s.push(']');
        s
    }
}

// `Send + Sync` (the closures are pure), so that a codec can be shared
// between threads and kept in a `static`: the codecs of the runtime's types
// and of generated types without parameters are built once (`LazyLock`).
type Encoder<T> = Arc<dyn Fn(&T, &mut String) + Send + Sync>;
type Decoder<T> = Arc<dyn Fn(&JsonValue, &Path<'_>) -> Result<T, DecodeError> + Send + Sync>;

/// Encodes values of `T` as JSON text and decodes them back, validating.
pub struct Codec<T> {
    enc: Encoder<T>,
    dec: Decoder<T>,
    /// Whether the encoding can be `null` (`Unit`, `Option`): an `Option` of
    /// such a type boxes `some` as `{"some": ...}`.
    nullable: bool,
}

impl<T> Clone for Codec<T> {
    fn clone(&self) -> Codec<T> {
        Codec { enc: self.enc.clone(), dec: self.dec.clone(), nullable: self.nullable }
    }
}

impl<T: 'static> Codec<T> {
    pub fn new(
        enc: impl Fn(&T, &mut String) + Send + Sync + 'static,
        dec: impl Fn(&JsonValue, &Path<'_>) -> Result<T, DecodeError> + Send + Sync + 'static,
    ) -> Codec<T> {
        Codec { enc: Arc::new(enc), dec: Arc::new(dec), nullable: false }
    }

    fn with_nullable(mut self) -> Codec<T> {
        self.nullable = true;
        self
    }

    /// `v` as JSON text.
    pub fn encode(&self, v: &T) -> String {
        let mut out = String::new();
        // the whole text, also when a codec calls it in the middle of
        // encoding a deep value (`map_codec` sorts its entries' text)
        if with_deep(|d| d.enc.depth).unwrap_or(0) == 0 {
            (self.enc)(v, &mut out);
        } else {
            isolated(|| (self.enc)(v, &mut out));
        }
        out
    }

    /// `v` as JSON, appended to `out`.
    pub fn encode_into(&self, v: &T, out: &mut String) {
        (self.enc)(v, out)
    }

    /// A value from JSON text; the error names the JSON path of the first
    /// malformed value.
    pub fn decode(&self, text: &str) -> Result<T, DecodeError> {
        (self.dec)(&parse_json(text)?, &Path::Text("$"))
    }

    /// A value from parsed JSON at `path` (`$` for a whole document).
    pub fn decode_value(&self, j: &JsonValue, path: &str) -> Result<T, DecodeError> {
        (self.dec)(j, &Path::Text(path))
    }

    /// A value from parsed JSON at `path`.
    pub fn decode_at(&self, j: &JsonValue, path: &Path<'_>) -> Result<T, DecodeError> {
        (self.dec)(j, path)
    }
}

/// A workflow's `start` and `resume`, recording the run's trace in the format
/// `leanto replay` reads (docs/workflows.md, proposals/recorders.md). Generated
/// code makes one (`workflow_recorder()`); `text` is the trace so far, byte
/// for byte as Lean writes it.
pub struct WorkflowRecorder<I, S, P, T> {
    name: String,
    start_fn: Arc<dyn Fn(I) -> T + Send + Sync>,
    resume_fn: Arc<dyn Fn(S, P) -> T + Send + Sync>,
    input: Codec<I>,
    step: Codec<T>,
    response: Codec<P>,
    input_json: String,
    steps: Vec<RecordedStep>,
}

/// One step of a trace: its JSON, and the JSON of the response the host gave
/// it (`None` until there is one: the last step).
struct RecordedStep {
    step: String,
    response: Option<String>,
}

impl<I: 'static, S: 'static, P: 'static, T: 'static> WorkflowRecorder<I, S, P, T> {
    /// A recorder of the workflow `name`, with its `start` and `resume`, and
    /// the codecs of its input, of each step and of each response.
    pub fn new(
        name: &str,
        start: Arc<dyn Fn(I) -> T + Send + Sync>,
        resume: Arc<dyn Fn(S, P) -> T + Send + Sync>,
        input: Codec<I>,
        step: Codec<T>,
        response: Codec<P>,
    ) -> WorkflowRecorder<I, S, P, T> {
        WorkflowRecorder {
            name: name.to_string(),
            start_fn: start,
            resume_fn: resume,
            input,
            step,
            response,
            input_json: String::from("null"),
            steps: Vec::new(),
        }
    }

    /// The workflow's Lean name (what `leanto replay` runs).
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The workflow's `start`, beginning a new trace.
    pub fn start(&mut self, input: I) -> T {
        self.input_json = self.input.encode(&input);
        self.steps.clear();
        let step = (self.start_fn)(input);
        self.record(step)
    }

    /// The workflow's `resume`, recording `response` for the last step.
    ///
    /// # Panics
    ///
    /// When there is no step yet (`start` has not been called).
    pub fn resume(&mut self, state: S, response: P) -> T {
        if self.steps.is_empty() {
            panic!("{}: resume before start", self.name);
        }
        let text = self.response.encode(&response);
        // Lean's `Option` of the response: boxed when the response can be null
        let boxed = if self.response.nullable { format!("{{\"some\":{text}}}") } else { text };
        // written with the step `resume` returns for it: a `resume` that panics
        // leaves the request unanswered (a response with no step after it
        // diverges in `leanto replay`)
        let step = (self.resume_fn)(state, response);
        if let Some(last) = self.steps.last_mut() {
            last.response = Some(boxed);
        }
        self.record(step)
    }

    fn record(&mut self, step: T) -> T {
        let text = self.step.encode(&step);
        self.steps.push(RecordedStep { step: text, response: None });
        step
    }

    /// The trace so far as JSON text, the file `leanto replay` reads.
    pub fn text(&self) -> String {
        let mut out = String::from("{\"workflow\":");
        out += &string_codec().encode(&self.name);
        out += ",\"input\":";
        out += &self.input_json;
        out += ",\"steps\":[";
        for (i, s) in self.steps.iter().enumerate() {
            if i > 0 {
                out += ",";
            }
            out += "{\"step\":";
            out += &s.step;
            out += ",\"response\":";
            out += s.response.as_deref().unwrap_or("null");
            out += "}";
        }
        out + "]}"
    }
}

/// A string of decimal digits without leading zeros (and an optional `-`
/// when `signed`, never `-0`), as text.
fn decode_digits(j: &JsonValue, path: &Path<'_>, what: &str, signed: bool) -> Result<String, DecodeError> {
    if let JsonValue::Str(u) = j {
        if let Ok(s) = String::from_utf16(u) {
            let d = if signed { s.strip_prefix('-').unwrap_or(&s) } else { &s };
            let canonical = d == "0" || (!d.is_empty() && !d.starts_with('0') && d.bytes().all(|b| b.is_ascii_digit()));
            if canonical && s != "-0" {
                return Ok(s);
            }
        }
    }
    expected(path, &format!("{what} as a string of decimal digits"), Some(j))
}

/// `Nat`: a string of decimal digits, `"0"` or without leading zeros.
#[cfg(feature = "bigint")]
pub fn nat_codec() -> Codec<Nat> {
    static CODEC: LazyLock<Codec<Nat>> = LazyLock::new(|| {
        Codec::new(
            |v: &Nat, out: &mut String| json_str(out, &v.to_string()),
            |j: &JsonValue, path: &Path<'_>| {
                let s = decode_digits(j, path, "a Nat", false)?;
                Ok(s.parse().unwrap_or_default())
            },
        )
    });
    CODEC.clone()
}

/// `Float`: its IEEE-754 bits as a string of 16 hex digits, `"0x…"` (docs/design.md §3.5),
/// so every value round-trips exactly (`-0.0`, `±Inf`, a NaN's bits, subnormals).
pub fn float_codec() -> Codec<f64> {
    Codec::new(
        |v: &f64, out: &mut String| {
            out.push('"');
            out.push_str(&format!("0x{:016x}", v.to_bits()));
            out.push('"');
        },
        |j: &JsonValue, path: &Path<'_>| {
            let u = match j {
                JsonValue::Str(u) => u,
                _ => return expected(path, "a Float (its IEEE-754 bits as \"0x\" and 16 hex digits)", Some(j)),
            };
            if u.len() != 18 || u[0] != '0' as u16 || u[1] != 'x' as u16 {
                return expected(path, "a Float (its IEEE-754 bits as \"0x\" and 16 hex digits)", Some(j));
            }
            let mut bits: u64 = 0;
            for c in &u[2..] {
                let d = match *c {
                    0x30..=0x39 => c - 0x30,
                    0x61..=0x66 => c - 0x61 + 10,
                    _ => return expected(path, "a Float (its IEEE-754 bits as \"0x\" and 16 hex digits)", Some(j)),
                };
                bits = bits << 4 | d as u64;
            }
            Ok(float_of_bits(bits))
        },
    )
}

/// `Fin n`: a `Nat` below `n` (given as decimal digits).
#[cfg(feature = "bigint")]
pub fn fin_codec(bound: &'static str) -> Codec<Nat> {
    let n: Nat = bound.parse().unwrap_or_default();
    Codec::new(
        |v: &Nat, out: &mut String| json_str(out, &v.to_string()),
        move |j: &JsonValue, path: &Path<'_>| {
            let s = decode_digits(j, path, "a Nat", false)?;
            let v: Nat = s.parse().unwrap_or_default();
            if v >= n {
                return decode_error(path, format!("{s} is out of range for Fin {bound}"));
            }
            Ok(v)
        },
    )
}

/// `Int`: a string of decimal digits with an optional `-` (never `"-0"`).
#[cfg(feature = "bigint")]
pub fn int_codec() -> Codec<Int> {
    static CODEC: LazyLock<Codec<Int>> = LazyLock::new(|| {
        Codec::new(
            |v: &Int, out: &mut String| json_str(out, &v.to_string()),
            |j: &JsonValue, path: &Path<'_>| {
                let s = decode_digits(j, path, "an Int", true)?;
                Ok(s.parse().unwrap_or_default())
            },
        )
    });
    CODEC.clone()
}

fn uint_codec<T: TryFrom<u64> + Into<u64> + Copy + 'static>(bits: u32) -> Codec<T> {
    Codec::new(
        |v: &T, out: &mut String| json_str(out, &(*v).into().to_string()),
        move |j: &JsonValue, path: &Path<'_>| {
            let s = decode_digits(j, path, &format!("a UInt{bits}"), false)?;
            match s.parse::<u64>().ok().and_then(|n| T::try_from(n).ok()) {
                Some(n) => Ok(n),
                None => decode_error(path, format!("{s} is out of range for UInt{bits}")),
            }
        },
    )
}

/// `UInt8`: like `Nat`, below 2^8.
pub fn uint8_codec() -> Codec<u8> {
    static CODEC: LazyLock<Codec<u8>> = LazyLock::new(|| uint_codec(8));
    CODEC.clone()
}

/// `UInt16`: like `Nat`, below 2^16.
pub fn uint16_codec() -> Codec<u16> {
    static CODEC: LazyLock<Codec<u16>> = LazyLock::new(|| uint_codec(16));
    CODEC.clone()
}

/// `UInt32`: like `Nat`, below 2^32.
pub fn uint32_codec() -> Codec<u32> {
    static CODEC: LazyLock<Codec<u32>> = LazyLock::new(|| uint_codec(32));
    CODEC.clone()
}

/// `UInt64`: like `Nat`, below 2^64.
pub fn uint64_codec() -> Codec<u64> {
    static CODEC: LazyLock<Codec<u64>> = LazyLock::new(|| uint_codec(64));
    CODEC.clone()
}

/// `IntN`: a string of decimal digits, an optional leading `-` (never `-0`),
/// in `[-2^(bits-1), 2^(bits-1)-1]`.
fn sint_codec<T: TryFrom<i64> + Into<i64> + Copy + 'static>(bits: u32) -> Codec<T> {
    Codec::new(
        |v: &T, out: &mut String| json_str(out, &(*v).into().to_string()),
        move |j: &JsonValue, path: &Path<'_>| {
            let s = decode_digits(j, path, &format!("an Int{bits}"), true)?;
            match s.parse::<i64>().ok().and_then(|n| T::try_from(n).ok()) {
                Some(n) => Ok(n),
                None => decode_error(path, format!("{s} is out of range for Int{bits}")),
            }
        },
    )
}

/// `Int8`: -128..127.
pub fn sint8_codec() -> Codec<i8> {
    static CODEC: LazyLock<Codec<i8>> = LazyLock::new(|| sint_codec(8));
    CODEC.clone()
}

/// `Int16`: -32768..32767.
pub fn sint16_codec() -> Codec<i16> {
    static CODEC: LazyLock<Codec<i16>> = LazyLock::new(|| sint_codec(16));
    CODEC.clone()
}

/// `Int32`: -2^31..2^31-1.
pub fn sint32_codec() -> Codec<i32> {
    static CODEC: LazyLock<Codec<i32>> = LazyLock::new(|| sint_codec(32));
    CODEC.clone()
}

/// `Int64`/`ISize`: -2^63..2^63-1.
pub fn sint64_codec() -> Codec<i64> {
    static CODEC: LazyLock<Codec<i64>> = LazyLock::new(|| sint_codec(64));
    CODEC.clone()
}

/// A JSON number that is a whole number of magnitude at most 2^53 - 1.
fn safe_integer(j: &JsonValue) -> Option<i64> {
    let JsonValue::Number(n) = j else { return None };
    let x: f64 = n.parse().ok()?;
    if x.fract() == 0.0 && x.abs() <= MAX53 as f64 { Some(x as i64) } else { None }
}

/// `Nat53`: a JSON number.
pub fn n53_codec() -> Codec<u64> {
    static CODEC: LazyLock<Codec<u64>> = LazyLock::new(|| {
        Codec::new(
            |v: &u64, out: &mut String| out.push_str(&v.to_string()),
            |j: &JsonValue, path: &Path<'_>| match safe_integer(j) {
                Some(n) if n >= 0 => Ok(n as u64),
                _ => expected(path, "a Nat53 (a whole number from 0 to 2^53 - 1)", Some(j)),
            },
        )
    });
    CODEC.clone()
}

/// `Int53`: a JSON number.
pub fn i53_codec() -> Codec<i64> {
    static CODEC: LazyLock<Codec<i64>> = LazyLock::new(|| {
        Codec::new(
            |v: &i64, out: &mut String| out.push_str(&v.to_string()),
            |j: &JsonValue, path: &Path<'_>| match safe_integer(j) {
                Some(n) => Ok(n),
                None => expected(path, "an Int53 (a whole number of magnitude below 2^53)", Some(j)),
            },
        )
    });
    CODEC.clone()
}

pub fn bool_codec() -> Codec<bool> {
    static CODEC: LazyLock<Codec<bool>> = LazyLock::new(|| {
        Codec::new(
            |v: &bool, out: &mut String| out.push_str(if *v { "true" } else { "false" }),
            |j: &JsonValue, path: &Path<'_>| match j {
                JsonValue::Bool(b) => Ok(*b),
                _ => expected(path, "a boolean", Some(j)),
            },
        )
    });
    CODEC.clone()
}

/// Lean strings are Unicode scalar values: a lone surrogate is rejected.
pub fn string_codec() -> Codec<String> {
    static CODEC: LazyLock<Codec<String>> = LazyLock::new(|| {
        Codec::new(
            |v: &String, out: &mut String| json_str(out, v),
            |j: &JsonValue, path: &Path<'_>| match j {
                JsonValue::Str(u) => match String::from_utf16(u) {
                    Ok(s) => Ok(s),
                    Err(_) => decode_error(path, "a string with a lone surrogate is not a Lean String".to_string()),
                },
                _ => expected(path, "a string", Some(j)),
            },
        )
    });
    CODEC.clone()
}

/// `Char`: a string of exactly one code point (not a surrogate).
pub fn char_codec() -> Codec<char> {
    static CODEC: LazyLock<Codec<char>> = LazyLock::new(|| {
        Codec::new(
            |v: &char, out: &mut String| {
                out.push('"');
                json_char(out, *v);
                out.push('"');
            },
            |j: &JsonValue, path: &Path<'_>| {
                if let JsonValue::Str(u) = j {
                    let mut cs = char::decode_utf16(u.iter().copied());
                    if let (Some(Ok(c)), None) = (cs.next(), cs.next()) {
                        return Ok(c);
                    }
                }
                expected(path, "a Char (a string of one code point)", Some(j))
            },
        )
    });
    CODEC.clone()
}

/// `Unit`: `null`.
pub fn unit_codec() -> Codec<()> {
    static CODEC: LazyLock<Codec<()>> = LazyLock::new(|| {
        Codec::new(
            |_: &(), out: &mut String| out.push_str("null"),
            |j: &JsonValue, path: &Path<'_>| match j {
                JsonValue::Null => Ok(()),
                _ => expected(path, "null", Some(j)),
            },
        )
        .with_nullable()
    });
    CODEC.clone()
}

/// `List α` / `Array α`: a JSON array.
pub fn list_codec<A: 'static>(a: Codec<A>) -> Codec<List<A>> {
    let d = a.clone();
    let enc: Encoder<List<A>> = Arc::new(move |v: &List<A>, out: &mut String| {
        out.push('[');
        for (i, x) in v.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            a.encode_into(x, out);
        }
        out.push(']');
    });
    let dec: Decoder<List<A>> = Arc::new(move |j: &JsonValue, path: &Path<'_>| match j {
        JsonValue::Array(xs) => xs
            .iter()
            .enumerate()
            .map(|(i, x)| d.decode_at(x, &Path::Index(path, i)))
            .collect(),
        _ => expected(path, "an array", Some(j)),
    });
    // lists of lists of … (a tree's children) by passes of `DEEP_SEGMENT` levels
    Codec::new(
        move |v: &List<A>, out: &mut String| deep_encode(v, Arc::as_ptr(&v.0) as Addr, &enc, out),
        move |j: &JsonValue, path: &Path<'_>| deep_decode(j, path, &dec),
    )
}

/// `Vector α n`: a JSON array of exactly `n` elements.
pub fn vector_codec<A: 'static>(a: Codec<A>, n: usize) -> Codec<List<A>> {
    let list = list_codec(a);
    let e = list.clone();
    Codec::new(
        move |v: &List<A>, out: &mut String| e.encode_into(v, out),
        move |j: &JsonValue, path: &Path<'_>| match j {
            JsonValue::Array(xs) if xs.len() != n => {
                decode_error(path, format!("expected a Vector of {n} elements, got an array of {}", xs.len()))
            }
            _ => list.decode_at(j, path),
        },
    )
}

/// The value of member `key` of object members `o`, if any (the last one).
fn member_of<'a>(o: &'a [(String, JsonValue)], key: &str) -> Option<&'a JsonValue> {
    o.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v)
}

/// `Option α`: `null` for `none`; `some v` is `v`, or `{"some": v}` when `v`'s
/// own encoding can be `null` (`Option (Option α)`, `Option Unit`).
pub fn option_codec<A: 'static>(a: Codec<A>) -> Codec<Option<A>> {
    let boxed = a.nullable;
    let d = a.clone();
    Codec::new(
        move |v: &Option<A>, out: &mut String| match v {
            None => out.push_str("null"),
            Some(x) if boxed => {
                out.push('{');
                json_key(out, "some");
                a.encode_into(x, out);
                out.push('}');
            }
            Some(x) => a.encode_into(x, out),
        },
        move |j: &JsonValue, path: &Path<'_>| match j {
            JsonValue::Null => Ok(None),
            _ if boxed => {
                let o = decode_object(j, path, "an object {\"some\": ...}")?;
                decode_field(o, path, "some", &d).map(Some)
            }
            _ => d.decode_at(j, path).map(Some),
        },
    )
    .with_nullable()
}

/// `Except ε α`: `{"ok": v}` or `{"error": e}`.
pub fn except_codec<E: 'static, A: 'static>(e: Codec<E>, a: Codec<A>) -> Codec<Result<A, E>> {
    let (de, da) = (e.clone(), a.clone());
    Codec::new(
        move |v: &Result<A, E>, out: &mut String| {
            out.push('{');
            match v {
                Ok(x) => {
                    json_key(out, "ok");
                    a.encode_into(x, out);
                }
                Err(x) => {
                    json_key(out, "error");
                    e.encode_into(x, out);
                }
            }
            out.push('}');
        },
        move |j: &JsonValue, path: &Path<'_>| {
            let what = "an object {\"ok\": ...} or {\"error\": ...}";
            let o = decode_object(j, path, what)?;
            // exactly one of the two (docs/design.md §3.5)
            if member_of(o, "ok").is_some() && member_of(o, "error").is_some() {
                return expected(path, what, Some(j));
            }
            if let Some(x) = member_of(o, "ok") {
                return da.decode_at(x, &Path::Key(path, "ok")).map(Ok);
            }
            if let Some(x) = member_of(o, "error") {
                return de.decode_at(x, &Path::Key(path, "error")).map(Err);
            }
            expected(path, what, Some(j))
        },
    )
}

/// `α × β`: a 2-element array.
pub fn prod_codec<A: 'static, B: 'static>(a: Codec<A>, b: Codec<B>) -> Codec<(A, B)> {
    let (da, db) = (a.clone(), b.clone());
    Codec::new(
        move |v: &(A, B), out: &mut String| {
            out.push('[');
            a.encode_into(&v.0, out);
            out.push(',');
            b.encode_into(&v.1, out);
            out.push(']');
        },
        move |j: &JsonValue, path: &Path<'_>| match j {
            JsonValue::Array(xs) if xs.len() == 2 => Ok((
                da.decode_at(&xs[0], &Path::Index(path, 0))?,
                db.decode_at(&xs[1], &Path::Index(path, 1))?,
            )),
            _ => expected(path, "a pair (an array of 2 elements)", Some(j)),
        },
    )
}

/// `Std.HashMap κ ν`: an array of `[key, value]` pairs, sorted by the JSON text
/// of the key (code point order), so equal maps give equal text. Duplicate
/// keys are rejected.
pub fn map_codec<K: Ord + 'static, V: 'static>(k: Codec<K>, v: Codec<V>) -> Codec<Map<K, V>> {
    let (dk, dv) = (k.clone(), v.clone());
    Codec::new(
        move |m: &Map<K, V>, out: &mut String| {
            let mut es: Vec<(String, String)> = m.iter().map(|(x, y)| (k.encode(x), v.encode(y))).collect();
            es.sort();
            out.push('[');
            for (i, (x, y)) in es.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push('[');
                out.push_str(x);
                out.push(',');
                out.push_str(y);
                out.push(']');
            }
            out.push(']');
        },
        move |j: &JsonValue, path: &Path<'_>| {
            let JsonValue::Array(es) = j else {
                return expected(path, "an array of [key, value] pairs", Some(j));
            };
            let mut kvs = Vec::with_capacity(es.len());
            for (i, e) in es.iter().enumerate() {
                let p = Path::Index(path, i);
                match e {
                    JsonValue::Array(kv) if kv.len() == 2 => kvs.push((
                        dk.decode_at(&kv[0], &Path::Index(&p, 0))?,
                        dv.decode_at(&kv[1], &Path::Index(&p, 1))?,
                    )),
                    _ => return expected(&p, "a [key, value] pair", Some(e)),
                }
            }
            let n = kvs.len();
            let m: Map<K, V> = kvs.into_iter().collect();
            if m.len() != n {
                return decode_error(path, "duplicate key in a map".to_string());
            }
            Ok(m)
        },
    )
}

/// `Std.HashSet α` (a map to `()`): an array of the elements, sorted by their
/// JSON text. Duplicates are rejected.
pub fn set_codec<K: Ord + 'static>(k: Codec<K>) -> Codec<Map<K, ()>> {
    let dk = k.clone();
    Codec::new(
        move |m: &Map<K, ()>, out: &mut String| {
            let mut es: Vec<String> = m.keys().map(|x| k.encode(x)).collect();
            es.sort();
            out.push('[');
            out.push_str(&es.join(","));
            out.push(']');
        },
        move |j: &JsonValue, path: &Path<'_>| {
            let JsonValue::Array(es) = j else {
                return expected(path, "an array (a set)", Some(j));
            };
            let mut xs = Vec::with_capacity(es.len());
            for (i, e) in es.iter().enumerate() {
                xs.push((dk.decode_at(e, &Path::Index(path, i))?, ()));
            }
            let n = xs.len();
            let m: Map<K, ()> = xs.into_iter().collect();
            if m.len() != n {
                return decode_error(path, "duplicate element in a set".to_string());
            }
            Ok(m)
        },
    )
}

/// A field of a type that holds itself ([`Rec`]): the codec of the value it
/// holds, by passes of at most [`DEEP_SEGMENT`] levels.
pub fn rec_codec<A: 'static>(a: Codec<A>) -> Codec<Rec<A>> {
    let nullable = a.nullable;
    let d = a.clone();
    let enc: Encoder<Rec<A>> = Arc::new(move |v: &Rec<A>, out: &mut String| a.encode_into(v, out));
    let dec: Decoder<Rec<A>> = Arc::new(move |j: &JsonValue, path: &Path<'_>| d.decode_at(j, path).map(Rec::new));
    let c = Codec::new(
        move |v: &Rec<A>, out: &mut String| deep_encode(v, v.addr(), &enc, out),
        move |j: &JsonValue, path: &Path<'_>| deep_decode(j, path, &dec),
    );
    if nullable { c.with_nullable() } else { c }
}

// Helpers for the generated codecs of structures and unions.

/// `j` as a JSON object: its members.
pub fn decode_object<'a>(j: &'a JsonValue, path: &Path<'_>, what: &str) -> Result<&'a [(String, JsonValue)], DecodeError> {
    match j {
        JsonValue::Object(o) => Ok(o),
        _ => expected(path, what, Some(j)),
    }
}

/// Member `key` of object `o` (at `path`), decoded; a missing member is an
/// error. Members the type does not have are ignored.
pub fn decode_field<T: 'static>(o: &[(String, JsonValue)], path: &Path<'_>, key: &str, c: &Codec<T>) -> Result<T, DecodeError> {
    match member_of(o, key) {
        Some(v) => c.decode_at(v, &Path::Key(path, key)),
        None => decode_error(path, format!("missing field \"{key}\"")),
    }
}

fn constructors(ty: &str, tags: &[&str]) -> String {
    let names: Vec<String> = tags
        .iter()
        .map(|t| {
            let mut s = String::new();
            json_str(&mut s, t);
            s
        })
        .collect();
    format!("a constructor of {ty} ({})", names.join(", "))
}

/// The `"tag"` of a union value: the index of one of `tags`.
pub fn decode_tag(o: &[(String, JsonValue)], path: &Path<'_>, ty: &str, tags: &[&str]) -> Result<usize, DecodeError> {
    let t = member_of(o, "tag");
    if let Some(JsonValue::Str(u)) = t {
        if let Some(i) = tags.iter().position(|x| x.encode_utf16().eq(u.iter().copied())) {
            return Ok(i);
        }
    }
    expected(&Path::Key(path, "tag"), &constructors(ty, tags), t)
}

/// A value of an enum-like inductive: the index of one of the constructor
/// names `tags`.
pub fn decode_enum(j: &JsonValue, path: &Path<'_>, ty: &str, tags: &[&str]) -> Result<usize, DecodeError> {
    if let JsonValue::Str(u) = j {
        if let Some(i) = tags.iter().position(|x| x.encode_utf16().eq(u.iter().copied())) {
            return Ok(i);
        }
    }
    expected(path, &constructors(ty, tags), Some(j))
}

// ---------------------------------------------------------------------------
// Float (IEEE-754 binary64, Lean's Float): a Rust `f64`.

/// Double the little-endian decimal digits in place (used for `2^k` of the
/// significand, which can exceed `u128`).
fn double_decimal(d: &mut Vec<u8>) {
    let mut carry = 0u8;
    for x in d.iter_mut() {
        let v = *x * 2 + carry;
        *x = v % 10;
        carry = v / 10;
    }
    if carry > 0 {
        d.push(carry);
    }
}

/// `Float.toString`: C's `%f` — six decimals of the exact binary value,
/// rounding half to even; `NaN`, `inf`, `-inf`, `-0.000000` for `-0.0`.
/// (Rust's `{:.6}` formats correctly but the conversion is spelled out in
/// the same exact terms as the other runtimes so they agree.)
pub fn float_to_string(x: f64) -> String {
    if x.is_nan() {
        return "NaN".to_string();
    }
    if x == f64::INFINITY {
        return "inf".to_string();
    }
    if x == f64::NEG_INFINITY {
        return "-inf".to_string();
    }
    let neg = x < 0.0 || (x == 0.0 && x.is_sign_negative());
    let v = x.abs();
    if v == 0.0 {
        return if neg { "-0.000000".to_string() } else { "0.000000".to_string() };
    }
    let b = v.to_bits();
    let e = ((b >> 52) & 0x7FF) as i64;
    let m = b & 0xFFFFFFFFFFFFF;
    let (m, exp) = if e == 0 { (m, -1074) } else { (m + (1 << 52), e - 1075) };
    let n: u128 = m as u128 * 15625; // |x|·10^6, exact (m < 2^53)
    let k = exp + 6; // i64
    let digits = if k >= 0 {
        // the value is an integer n·2^k: its decimal digits by doubling
        let mut d: Vec<u8> = n.to_string().into_bytes().into_iter().map(|c| c - b'0').rev().collect();
        for _ in 0..k {
            double_decimal(&mut d);
        }
        let mut s: String = d.iter().rev().map(|x| (b'0' + x) as char).collect();
        while s.len() < 7 {
            s.insert(0, '0');
        }
        s
    } else {
        let d = -k; // ≤ 1074 + 52 + 6
        let q: u128 = if d < 128 {
            let p = 1u128 << d;
            let mut q = n >> d;
            let two_r = 2 * (n & (p - 1));
            if two_r > p || (two_r == p && q % 2 == 1) {
                q += 1;
            }
            q
        } else {
            // q = 0 (n < 2^67 ≤ 2^128 ≤ 2^d) and no rounding (2n < 2^d)
            0
        };
        let mut s = q.to_string();
        while s.len() < 7 {
            s.insert(0, '0');
        }
        s
    };
    let (a, b) = digits.split_at(digits.len() - 6);
    format!("{}{}.{}", if neg { "-" } else { "" }, a, b)
}

/// `Float.neg`: the sign is flipped, except a NaN, which keeps its canonical
/// bits (Lean's `Float` has one NaN).
pub fn float_neg(x: f64) -> f64 {
    canon(-x)
}

/// `Float.ofBits`: the double with the given IEEE-754 bits. A NaN is Lean's
/// one canonical NaN, whatever payload the bits carried (Lean's
/// `Float.ofBits` canonicalises it; a non-canonical payload could not exist
/// in Lean, so the hosts' must not either).
pub fn float_of_bits(bits: u64) -> f64 {
    canon(f64::from_bits(bits))
}

/// `Float.floor`/`ceil`/`round`/`abs`/`sqrt`: the host's operation; a NaN
/// result is Lean's one canonical NaN, whatever the operand's payload (on
/// some platforms the host would keep it).
pub fn float_floor(x: f64) -> f64 {
    canon(x.floor())
}

pub fn float_ceil(x: f64) -> f64 {
    canon(x.ceil())
}

pub fn float_round(x: f64) -> f64 {
    canon(x.round())
}

pub fn float_abs(x: f64) -> f64 {
    canon(x.abs())
}

pub fn float_sqrt(x: f64) -> f64 {
    canon(x.sqrt())
}

/// `Float.pow`: C `pow`; a NaN result is Lean's one canonical NaN.
pub fn float_pow(x: f64, y: f64) -> f64 {
    canon(x.powf(y))
}

/// Lean's one NaN in place of any NaN. The test is on the bits, not
/// `r.is_nan()`: with `r.is_nan()`, the optimiser removed the branch around
/// `sqrt` (rustc 1.99, opt-level 1 and 3, x86-64 and aarch64: the code was a
/// bare `sqrtsd`), so the hardware's NaN came out, and on x86-64 that is the
/// default NaN with the sign bit set (0xfff8000000000000). An integer compare
/// on the bits is kept.
#[inline]
fn canon(r: f64) -> f64 {
    if (r.to_bits() & 0x7fff_ffff_ffff_ffff) > 0x7ff0_0000_0000_0000 {
        f64::from_bits(0x7ff8000000000000)
    } else {
        r
    }
}

/// The arithmetic: a NaN result is Lean's one canonical NaN, whatever the
/// operands' signs and payloads (`nan / -0` would flip its sign).
pub fn float_add(a: f64, b: f64) -> f64 {
    canon(a + b)
}

pub fn float_sub(a: f64, b: f64) -> f64 {
    canon(a - b)
}

pub fn float_mul(a: f64, b: f64) -> f64 {
    canon(a * b)
}

pub fn float_div(a: f64, b: f64) -> f64 {
    canon(a / b)
}

/// `Float.minimum`/`Float.maximum`: IEEE 754-2019 (NaN propagates,
/// `-0 < +0`). Rust's `f64::min`/`max` return the non-NaN operand instead.
pub fn float_min(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        return f64::from_bits(0x7ff8000000000000);
    }
    if a == b {
        if a == 0.0 {
            return if a.is_sign_negative() || b.is_sign_negative() { -0.0 } else { 0.0 };
        }
        return a;
    }
    if a < b {
        a
    } else {
        b
    }
}

/// `Float.maximum` (see `float_min`).
pub fn float_max(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        return f64::from_bits(0x7ff8000000000000);
    }
    if a == b {
        if a == 0.0 {
            return if a.is_sign_negative() && b.is_sign_negative() { -0.0 } else { 0.0 };
        }
        return a;
    }
    if a > b {
        a
    } else {
        b
    }
}

/// `Float.ofNat`/`Nat.toFloat`: the nearest double, ties to even.
#[cfg(feature = "bigint")]
pub fn float_of_nat(n: Nat) -> f64 {
    match n.to_u64() {
        Some(x) => x as f64,
        None => ToPrimitive::to_f64(&n.to_big()).unwrap_or(f64::INFINITY),
    }
}

/// `Float.ofInt`.
#[cfg(feature = "bigint")]
pub fn float_of_int(n: Int) -> f64 {
    match n.to_i64() {
        Some(x) => x as f64,
        None => {
            let b = n.to_big();
            match ToPrimitive::to_f64(&b) {
                Some(x) => x,
                None => {
                    if b.sign() == num_bigint::Sign::Minus {
                        f64::NEG_INFINITY
                    } else {
                        f64::INFINITY
                    }
                }
            }
        }
    }
}

/// `Float.ofScientific m s e`: `m × 10^e` with the decimal point shifted
/// left when `s` (`2.5` is `25, true, 1`), as Lean's fast path; the slow
/// path (`m ≥ 2^53` or `e > 22`) is a correctly rounded decimal parse
/// (`f64::from_str`, C `strtod`), which is what Lean's
/// `Float.Model.ofScientific` specifies.
#[cfg(feature = "bigint")]
pub fn float_of_scientific(m: &Nat, s: bool, e: &Nat) -> f64 {
    let mf = float_of_nat(m.clone());
    let ef = float_of_nat(e.clone());
    if m < &Nat::from(1u64 << 53) && ef <= 22.0 {
        let p = 10f64.powi(ef as i32); // exact for e ≤ 22
        return if s { mf / p } else { mf * p };
    }
    let e_s = if s { "-" } else { "" };
    format!("{}e{}{}", m, e_s, e)
        .parse()
        .unwrap_or(if s { 0.0 } else { f64::INFINITY })
}

// ---------------------------------------------------------------------------
// `Std.TreeMap` and `Std.TreeSet` (docs/design.md §3.3.1): a persistent AVL
// tree in key order, its nodes shared by `Arc`. An update copies the nodes on
// its path (O(log n)); an older version stays exact, so no copy-on-write is
// needed. Keys compare by `Ord`, which for Nat, Int, String, char, bool and the
// unsigned integers is Lean's `compare` (a String's `Ord` is its UTF-8 bytes').

type TreeLink<K, V> = Option<Arc<TreeNode<K, V>>>;

struct TreeNode<K, V> {
    key: K,
    value: V,
    left: TreeLink<K, V>,
    right: TreeLink<K, V>,
    height: u32,
    size: usize,
}

fn tree_height<K, V>(t: &TreeLink<K, V>) -> u32 {
    t.as_ref().map_or(0, |n| n.height)
}

fn tree_size<K, V>(t: &TreeLink<K, V>) -> usize {
    t.as_ref().map_or(0, |n| n.size)
}

fn tree_node<K, V>(key: K, value: V, left: TreeLink<K, V>, right: TreeLink<K, V>) -> TreeLink<K, V> {
    let height = 1 + tree_height(&left).max(tree_height(&right));
    let size = 1 + tree_size(&left) + tree_size(&right);
    Some(Arc::new(TreeNode { key, value, left, right, height, size }))
}

/// A node whose subtrees differ in height by at most 2, rotated into balance.
fn tree_balance<K: Clone, V: Clone>(key: K, value: V, left: TreeLink<K, V>, right: TreeLink<K, V>) -> TreeLink<K, V> {
    let (hl, hr) = (tree_height(&left), tree_height(&right));
    if hl > hr + 1 {
        let l = left.expect("left-heavy node has a left child");
        if tree_height(&l.left) >= tree_height(&l.right) {
            return tree_node(l.key.clone(), l.value.clone(), l.left.clone(), tree_node(key, value, l.right.clone(), right));
        }
        let lr = l.right.clone().expect("left-right child");
        return tree_node(
            lr.key.clone(),
            lr.value.clone(),
            tree_node(l.key.clone(), l.value.clone(), l.left.clone(), lr.left.clone()),
            tree_node(key, value, lr.right.clone(), right),
        );
    }
    if hr > hl + 1 {
        let r = right.expect("right-heavy node has a right child");
        if tree_height(&r.right) >= tree_height(&r.left) {
            return tree_node(r.key.clone(), r.value.clone(), tree_node(key, value, left, r.left.clone()), r.right.clone());
        }
        let rl = r.left.clone().expect("right-left child");
        return tree_node(
            rl.key.clone(),
            rl.value.clone(),
            tree_node(key, value, left, rl.left.clone()),
            tree_node(r.key.clone(), r.value.clone(), rl.right.clone(), r.right.clone()),
        );
    }
    tree_node(key, value, left, right)
}

fn tree_insert<K: Ord + Clone, V: Clone>(t: &TreeLink<K, V>, k: K, v: V) -> TreeLink<K, V> {
    match t {
        None => tree_node(k, v, None, None),
        Some(n) => match k.cmp(&n.key) {
            std::cmp::Ordering::Less => tree_balance(n.key.clone(), n.value.clone(), tree_insert(&n.left, k, v), n.right.clone()),
            std::cmp::Ordering::Greater => tree_balance(n.key.clone(), n.value.clone(), n.left.clone(), tree_insert(&n.right, k, v)),
            std::cmp::Ordering::Equal => tree_node(k, v, n.left.clone(), n.right.clone()),
        },
    }
}

fn tree_erase_min<K: Clone, V: Clone>(n: &TreeNode<K, V>) -> TreeLink<K, V> {
    match &n.left {
        None => n.right.clone(),
        Some(l) => tree_balance(n.key.clone(), n.value.clone(), tree_erase_min(l), n.right.clone()),
    }
}

fn tree_erase<K: Ord + Clone, V: Clone>(t: &TreeLink<K, V>, k: &K) -> TreeLink<K, V> {
    let n = t.as_ref()?;
    match k.cmp(&n.key) {
        std::cmp::Ordering::Less => tree_balance(n.key.clone(), n.value.clone(), tree_erase(&n.left, k), n.right.clone()),
        std::cmp::Ordering::Greater => tree_balance(n.key.clone(), n.value.clone(), n.left.clone(), tree_erase(&n.right, k)),
        std::cmp::Ordering::Equal => match (&n.left, &n.right) {
            (None, _) => n.right.clone(),
            (_, None) => n.left.clone(),
            (Some(_), Some(r)) => {
                let mut m = r;
                while let Some(next) = &m.left {
                    m = next;
                }
                tree_balance(m.key.clone(), m.value.clone(), n.left.clone(), tree_erase_min(r))
            }
        },
    }
}

fn tree_find<'a, K: Ord, V>(mut t: &'a TreeLink<K, V>, k: &K) -> Option<&'a TreeNode<K, V>> {
    while let Some(n) = t {
        match k.cmp(&n.key) {
            std::cmp::Ordering::Equal => return Some(n),
            std::cmp::Ordering::Less => t = &n.left,
            std::cmp::Ordering::Greater => t = &n.right,
        }
    }
    None
}

/// A balanced tree of sorted entries, in linear time.
fn tree_build<K: Clone, V: Clone>(es: &[(K, V)]) -> TreeLink<K, V> {
    if es.is_empty() {
        return None;
    }
    let mid = es.len() / 2;
    tree_node(es[mid].0.clone(), es[mid].1.clone(), tree_build(&es[..mid]), tree_build(&es[mid + 1..]))
}

fn tree_collect<'a, K, V>(t: &'a TreeLink<K, V>, out: &mut Vec<&'a TreeNode<K, V>>) {
    if let Some(n) = t {
        tree_collect(&n.left, out);
        out.push(n);
        tree_collect(&n.right, out);
    }
}

/// The nodes of a tree, in key order.
fn tree_nodes<K, V>(t: &TreeLink<K, V>) -> Vec<&TreeNode<K, V>> {
    let mut out = Vec::with_capacity(tree_size(t));
    tree_collect(t, &mut out);
    out
}

/// `Std.TreeMap K V` (a `Std.TreeSet K` is `TreeMap<K, ()>`).
pub struct TreeMap<K, V>(TreeLink<K, V>);

impl<K, V> Clone for TreeMap<K, V> {
    fn clone(&self) -> TreeMap<K, V> {
        TreeMap(self.0.clone())
    }
}

impl<K, V> Default for TreeMap<K, V> {
    fn default() -> TreeMap<K, V> {
        TreeMap(None)
    }
}

impl<K: Ord + Clone, V: Clone> TreeMap<K, V> {
    pub fn new() -> TreeMap<K, V> {
        TreeMap(None)
    }

    pub fn insert(self, k: K, v: V) -> TreeMap<K, V> {
        TreeMap(tree_insert(&self.0, k, v))
    }

    pub fn erase(self, k: &K) -> TreeMap<K, V> {
        TreeMap(tree_erase(&self.0, k))
    }

    /// `m[k]?`.
    pub fn get_opt(&self, k: &K) -> Option<V> {
        tree_find(&self.0, k).map(|n| n.value.clone())
    }

    /// `m.getD k d`.
    pub fn get_d(&self, k: &K, d: V) -> V {
        self.get_opt(k).unwrap_or(d)
    }

    pub fn contains_key(&self, k: &K) -> bool {
        tree_find(&self.0, k).is_some()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    #[cfg(feature = "bigint")]
    pub fn size(&self) -> Nat {
        Nat::from_usize(tree_size(&self.0))
    }

    /// `m.filter f`, keeping the entries `f` holds for.
    pub fn filter(self, mut f: impl FnMut(&K, &V) -> bool) -> TreeMap<K, V> {
        let kept: Vec<(K, V)> = tree_nodes(&self.0).into_iter().filter(|n| f(&n.key, &n.value)).map(|n| (n.key.clone(), n.value.clone())).collect();
        TreeMap(tree_build(&kept))
    }

    /// The set's `filter`.
    pub fn filter_keys(self, mut f: impl FnMut(&K) -> bool) -> TreeMap<K, V> {
        self.filter(|k, _| f(k))
    }

    pub fn all(&self, mut f: impl FnMut(&K, &V) -> bool) -> bool {
        tree_nodes(&self.0).into_iter().all(|n| f(&n.key, &n.value))
    }

    pub fn any(&self, mut f: impl FnMut(&K, &V) -> bool) -> bool {
        tree_nodes(&self.0).into_iter().any(|n| f(&n.key, &n.value))
    }

    pub fn all_keys(&self, mut f: impl FnMut(&K) -> bool) -> bool {
        tree_nodes(&self.0).into_iter().all(|n| f(&n.key))
    }

    pub fn any_keys(&self, mut f: impl FnMut(&K) -> bool) -> bool {
        tree_nodes(&self.0).into_iter().any(|n| f(&n.key))
    }

    /// `m.foldl f init`: `f acc k v` over the entries in key order.
    pub fn foldl<D>(&self, init: D, mut f: impl FnMut(D, &K, &V) -> D) -> D {
        tree_nodes(&self.0).into_iter().fold(init, |acc, n| f(acc, &n.key, &n.value))
    }

    /// The set's `foldl`.
    pub fn foldl_keys<D>(&self, init: D, mut f: impl FnMut(D, &K) -> D) -> D {
        tree_nodes(&self.0).into_iter().fold(init, |acc, n| f(acc, &n.key))
    }

    pub fn min_key(&self) -> Option<K> {
        let mut t = self.0.as_ref()?;
        while let Some(l) = &t.left {
            t = l;
        }
        Some(t.key.clone())
    }

    pub fn max_key(&self) -> Option<K> {
        let mut t = self.0.as_ref()?;
        while let Some(r) = &t.right {
            t = r;
        }
        Some(t.key.clone())
    }

    /// The keys, in key order.
    pub fn key_list(&self) -> List<K> {
        tree_nodes(&self.0).into_iter().map(|n| n.key.clone()).collect()
    }

    /// The entries, in key order.
    pub fn to_list(&self) -> List<(K, V)> {
        tree_nodes(&self.0).into_iter().map(|n| (n.key.clone(), n.value.clone())).collect()
    }

    /// The values, in key order.
    pub fn value_list(&self) -> List<V> {
        tree_nodes(&self.0).into_iter().map(|n| n.value.clone()).collect()
    }

    /// `Std.TreeMap.ofList`: a later pair for a key replaces an earlier one.
    pub fn of_list(xs: List<(K, V)>) -> TreeMap<K, V> {
        xs.into_iter().fold(TreeMap::new(), |m, (k, v)| m.insert(k, v))
    }
}

impl<K: Ord + Clone> TreeMap<K, ()> {
    /// `Std.TreeSet.ofList`.
    pub fn of_keys(xs: List<K>) -> TreeMap<K, ()> {
        xs.into_iter().fold(TreeMap::new(), |m, k| m.insert(k, ()))
    }
}

impl<K: PartialEq, V: PartialEq> PartialEq for TreeMap<K, V> {
    fn eq(&self, other: &TreeMap<K, V>) -> bool {
        let (a, b) = (tree_nodes(&self.0), tree_nodes(&other.0));
        a.len() == b.len() && a.iter().zip(&b).all(|(x, y)| x.key == y.key && x.value == y.value)
    }
}

impl<K: Eq, V: Eq> Eq for TreeMap<K, V> {}

impl<K: fmt::Debug, V: fmt::Debug> fmt::Debug for TreeMap<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let nodes = tree_nodes(&self.0);
        f.debug_map().entries(nodes.iter().map(|n| (&n.key, &n.value))).finish()
    }
}

/// `Std.TreeMap κ ν`: an array of `[key, value]` pairs in key order; decoding
/// requires strictly increasing keys (docs/design.md §3.3.1).
pub fn tree_map_codec<K: Ord + Clone + 'static, V: Clone + 'static>(k: Codec<K>, v: Codec<V>) -> Codec<TreeMap<K, V>> {
    let dk = k.clone();
    let dv = v.clone();
    Codec::new(
        move |m: &TreeMap<K, V>, out: &mut String| {
            out.push('[');
            for (i, n) in tree_nodes(&m.0).into_iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push('[');
                k.encode_into(&n.key, out);
                out.push(',');
                v.encode_into(&n.value, out);
                out.push(']');
            }
            out.push(']');
        },
        move |j: &JsonValue, path: &Path<'_>| {
            let JsonValue::Array(es) = j else {
                return expected(path, "an array of [key, value] pairs", Some(j));
            };
            let mut kvs: Vec<(K, V)> = Vec::with_capacity(es.len());
            for (i, e) in es.iter().enumerate() {
                let p = Path::Index(path, i);
                match e {
                    JsonValue::Array(kv) if kv.len() == 2 => {
                        let key = dk.decode_at(&kv[0], &Path::Index(&p, 0))?;
                        if kvs.last().is_some_and(|(prev, _): &(K, V)| *prev >= key) {
                            return decode_error(&p, "keys must be strictly increasing: this key is not after the one before it".to_string());
                        }
                        kvs.push((key, dv.decode_at(&kv[1], &Path::Index(&p, 1))?));
                    }
                    _ => return expected(&p, "a [key, value] pair", Some(e)),
                }
            }
            Ok(TreeMap(tree_build(&kvs)))
        },
    )
}

/// `Std.TreeSet α`: an array of the elements in key order (strictly increasing on decode).
pub fn tree_set_codec<K: Ord + Clone + 'static>(k: Codec<K>) -> Codec<TreeMap<K, ()>> {
    let dk = k.clone();
    Codec::new(
        move |m: &TreeMap<K, ()>, out: &mut String| {
            out.push('[');
            for (i, n) in tree_nodes(&m.0).into_iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                k.encode_into(&n.key, out);
            }
            out.push(']');
        },
        move |j: &JsonValue, path: &Path<'_>| {
            let JsonValue::Array(es) = j else {
                return expected(path, "an array (a set)", Some(j));
            };
            let mut kvs: Vec<(K, ())> = Vec::with_capacity(es.len());
            for (i, e) in es.iter().enumerate() {
                let key = dk.decode_at(e, &Path::Index(path, i))?;
                if kvs.last().is_some_and(|(prev, _): &(K, ())| *prev >= key) {
                    return decode_error(&Path::Index(path, i), "keys must be strictly increasing: this key is not after the one before it".to_string());
                }
                kvs.push((key, ()));
            }
            Ok(TreeMap(tree_build(&kvs)))
        },
    )
}

impl<K: PartialOrd, V: PartialOrd> PartialOrd for TreeMap<K, V> {
    fn partial_cmp(&self, other: &TreeMap<K, V>) -> Option<std::cmp::Ordering> {
        let a: Vec<(&K, &V)> = tree_nodes(&self.0).into_iter().map(|n| (&n.key, &n.value)).collect();
        let b: Vec<(&K, &V)> = tree_nodes(&other.0).into_iter().map(|n| (&n.key, &n.value)).collect();
        a.partial_cmp(&b)
    }
}

impl<K: Ord, V: Ord> Ord for TreeMap<K, V> {
    fn cmp(&self, other: &TreeMap<K, V>) -> std::cmp::Ordering {
        let a: Vec<(&K, &V)> = tree_nodes(&self.0).into_iter().map(|n| (&n.key, &n.value)).collect();
        let b: Vec<(&K, &V)> = tree_nodes(&other.0).into_iter().map(|n| (&n.key, &n.value)).collect();
        a.cmp(&b)
    }
}

impl<K: std::hash::Hash, V: std::hash::Hash> std::hash::Hash for TreeMap<K, V> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let mut nodes = Vec::new();
        tree_collect(&self.0, &mut nodes);
        for n in nodes {
            n.key.hash(state);
            n.value.hash(state);
        }
    }
}
// @api-json: the API JSON codecs (docs/proposals/api-json.md), written only with
// `--json api`; the text above this line is the canonical runtime. UInt8/16/32
// and Nat53/Int53 are JSON numbers, a `Std.HashMap String` an object with its
// keys in code point order, and every other type is the canonical codec over
// these leaves. The API text is read by `api_parse_json`: a number keeps its
// literal and is decided on its digits (no f64), so `4.0` and `4e0` are the
// integer 4 while `4.5`, `1e-400` and `2^53` are refused; a repeated key keeps
// its last value, where the canonical parser rejects it.

/// The whole number that a JSON number's literal denotes, decided on its digits:
/// `None` when it is not an integer (a fraction, once the exponent is applied)
/// or is too large for any API integer (over 38 digits).
fn api_whole(raw: &str) -> Option<i128> {
    let (neg, body) = match raw.strip_prefix('-') {
        Some(b) => (true, b),
        None => (false, raw),
    };
    let (mant, exp) = match body.find(['e', 'E']) {
        Some(i) => (&body[..i], &body[i + 1..]),
        None => (body, ""),
    };
    let (int, frac) = match mant.find('.') {
        Some(i) => (&mant[..i], &mant[i + 1..]),
        None => (mant, ""),
    };
    // the exponent's magnitude, saturated (an exponent that large is out of range either way)
    let (exp_neg, exp_digits) = match exp.as_bytes().first() {
        Some(b'-') => (true, &exp[1..]),
        Some(b'+') => (false, &exp[1..]),
        _ => (false, exp),
    };
    let mut e: i64 = 0;
    for b in exp_digits.bytes() {
        e = (e * 10 + i64::from(b - b'0')).min(1 << 40);
    }
    let e = if exp_neg { -e } else { e };
    // the value is digits × 10^(e - len(frac)); trailing zeros move into the exponent
    let digits = format!("{int}{frac}");
    let digits = digits.trim_start_matches('0');
    if digits.is_empty() {
        return Some(0);
    }
    let trimmed = digits.trim_end_matches('0');
    let scale = e - frac.len() as i64 + (digits.len() - trimmed.len()) as i64;
    if scale < 0 || trimmed.len() as i64 + scale > 38 {
        return None;
    }
    let mag = trimmed.parse::<i128>().ok()?.checked_mul(10i128.checked_pow(scale as u32)?)?;
    Some(if neg { -mag } else { mag })
}

/// A JSON number's literal as Lean writes it: `Lean.JsonNumber` printing of
/// the mantissa `M` and exponent `e` (the value is `M / 10^e`): with `d` the
/// mantissa's digits, `exp = 9 + d - e` (clamped at 0 from below); the digits
/// split `e` places from the right (or `d + 9` when `exp` is negative), and a
/// negative `exp` is written `e<exp>` after a trailing-zero-stripped fraction.
/// So `1e-400` is `0.0000000001e-390`, not the full decimal expansion. An
/// exponent with more than 18 digits is not capped into a wrong number: it
/// is past every text length (the API parser caps a positive exponent at
/// 100000 in any case), and a negative one's printed digits are the
/// exponent's own, adjusted by a text length (`add_small`).
fn api_number_text(raw: &str) -> String {
    let (neg, body) = match raw.strip_prefix('-') {
        Some(b) => (true, b),
        None => (false, raw),
    };
    let (mant, exp) = match body.find(['e', 'E']) {
        Some(i) => (&body[..i], &body[i + 1..]),
        None => (body, ""),
    };
    let (int, frac) = match mant.find('.') {
        Some(i) => (&mant[..i], &mant[i + 1..]),
        None => (mant, ""),
    };
    let digits = format!("{int}{frac}");
    let digits = digits.trim_start_matches('0');
    let zero = digits.is_empty();
    let digits = if zero { "0" } else { digits };
    let sign = if neg && !zero { "-" } else { "" };
    let (exp_neg, exp_digits) = match exp.as_bytes().first() {
        Some(b'-') => (true, &exp[1..]),
        Some(b'+') => (false, &exp[1..]),
        _ => (false, exp),
    };
    let exp_digits = exp_digits.trim_start_matches('0');
    let exp_digits = if exp_digits.is_empty() { "0" } else { exp_digits };
    let saturated = exp_digits.len() > 18;
    let mut exp10: i128 = 0;
    if saturated {
        exp10 = 1_000_000_000_000_000_000;
    } else {
        for b in exp_digits.bytes() {
            exp10 = exp10 * 10 + i128::from(b - b'0');
        }
    }
    let e: i128 = frac.len() as i128 - if exp_neg { -exp10 } else { exp10 };
    if e < 0 {
        if saturated {
            return raw.to_string(); // a positive exponent past the parser's cap never arrives
        }
        let zeros = usize::try_from(-e).unwrap_or(usize::MAX);
        if zeros > 1_000_000 {
            return raw.to_string();
        }
        return format!("{sign}{digits}{}", "0".repeat(zeros));
    }
    if e == 0 {
        return format!("{sign}{digits}");
    }
    let d = digits.len() as i128;
    let exp_raw = 9 + d - e;
    let p = (if exp_raw < 0 { d + 9 } else { e }) as usize;
    let (left, rem) = if p >= digits.len() {
        ("0", digits)
    } else {
        (&digits[..digits.len() - p], &digits[digits.len() - p..])
    };
    if exp_raw >= 0 && rem.bytes().all(|b| b == b'0') {
        return format!("{sign}{left}");
    }
    let padded = format!("{}{}", "0".repeat(p - rem.len()), rem);
    let right = padded.trim_end_matches('0');
    if exp_raw < 0 {
        if saturated {
            // exp_raw = -(exp_digits + len(frac) - 9 - d), as a decimal string
            format!("{sign}{left}.{right}e-{}", add_small(exp_digits, frac.len() as i128 - 9 - d))
        } else {
            format!("{sign}{left}.{right}e{exp_raw}")
        }
    } else {
        format!("{sign}{left}.{right}")
    }
}

/// The decimal string `digits` (no sign, no leading zeros) plus the small
/// `delta` (either sign), as a decimal string.
fn add_small(digits: &str, delta: i128) -> String {
    let mut out: Vec<u8> = digits.bytes().collect();
    if delta >= 0 {
        let mut carry = delta;
        let mut i = out.len();
        while carry > 0 && i > 0 {
            i -= 1;
            let sum = i128::from(out[i] - b'0') + carry % 10;
            carry = carry / 10 + sum / 10;
            out[i] = b'0' + (sum % 10) as u8;
        }
        while carry > 0 {
            out.insert(0, b'0' + (carry % 10) as u8);
            carry /= 10;
        }
        return String::from_utf8(out).unwrap_or_default();
    }
    let mut borrow = -delta;
    let mut i = out.len();
    while borrow > 0 && i > 0 {
        i -= 1;
        let mut sum = i128::from(out[i] - b'0') - borrow % 10;
        borrow /= 10;
        if sum < 0 {
            sum += 10;
            borrow += 1;
        }
        out[i] = b'0' + sum as u8;
    }
    let s = String::from_utf8(out).unwrap_or_default();
    let s = s.trim_start_matches('0');
    if s.is_empty() { "0".to_string() } else { s.to_string() }
}

/// An API integer in `lo..=hi` from a JSON number, or the refusal. A number is
/// refused without its text, as the message names only the type (`got a number`).
fn api_int(j: &JsonValue, path: &Path<'_>, what: &str, lo: i128, hi: i128) -> Result<i128, DecodeError> {
    if let JsonValue::Number(raw) = j {
        return match api_whole(raw) {
            Some(n) if (lo..=hi).contains(&n) => Ok(n),
            _ => decode_error(path, format!("expected {what}, got a number")),
        };
    }
    expected(path, what, Some(j))
}

/// An integer type as a JSON number, in `lo..=hi`.
fn api_number<T>(what: &'static str, lo: i128, hi: i128) -> Codec<T>
where
    T: TryFrom<i128> + Into<i128> + Copy + 'static,
{
    Codec::new(
        |v: &T, out: &mut String| {
            let n: i128 = (*v).into();
            out.push_str(&n.to_string());
        },
        move |j: &JsonValue, path: &Path<'_>| {
            let n = api_int(j, path, what, lo, hi)?;
            match T::try_from(n) {
                Ok(x) => Ok(x),
                Err(_) => expected(path, what, Some(j)),
            }
        },
    )
}

/// `UInt8` in the API encoding: a JSON number.
pub fn api_uint8_codec() -> Codec<u8> {
    static CODEC: LazyLock<Codec<u8>> = LazyLock::new(|| api_number("a UInt8 (an integer from 0 to 255)", 0, 255));
    CODEC.clone()
}

/// `UInt16` in the API encoding: a JSON number.
pub fn api_uint16_codec() -> Codec<u16> {
    static CODEC: LazyLock<Codec<u16>> = LazyLock::new(|| api_number("a UInt16 (an integer from 0 to 65535)", 0, 65535));
    CODEC.clone()
}

/// `UInt32` in the API encoding: a JSON number.
pub fn api_uint32_codec() -> Codec<u32> {
    static CODEC: LazyLock<Codec<u32>> =
        LazyLock::new(|| api_number("a UInt32 (an integer from 0 to 4294967295)", 0, 4_294_967_295));
    CODEC.clone()
}

/// `Nat53` in the API encoding: a JSON number (the same as `n53_codec`, decided on the literal).
pub fn api_n53_codec() -> Codec<u64> {
    static CODEC: LazyLock<Codec<u64>> =
        LazyLock::new(|| api_number("a Nat53 (an integer from 0 to 2^53 - 1)", 0, MAX53 as i128));
    CODEC.clone()
}

/// `Int53` in the API encoding: a JSON number (the same as `i53_codec`, decided on the literal).
pub fn api_i53_codec() -> Codec<i64> {
    static CODEC: LazyLock<Codec<i64>> = LazyLock::new(|| {
        api_number("an Int53 (an integer from -(2^53 - 1) to 2^53 - 1)", -(MAX53 as i128), MAX53 as i128)
    });
    CODEC.clone()
}

/// `Std.HashMap String ν` in the API encoding: an object, `{"key": value, …}`,
/// its keys in code point order. A `Map` is ordered by its `String` keys, which
/// Rust compares as UTF-8 bytes: that is code point order, so the iteration
/// order is the sorted one.
pub fn api_object_codec<V: 'static>(v: Codec<V>) -> Codec<Map<String, V>> {
    let d = v.clone();
    Codec::new(
        move |m: &Map<String, V>, out: &mut String| {
            out.push('{');
            for (i, (k, x)) in m.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                json_key(out, k);
                v.encode_into(x, out);
            }
            out.push('}');
        },
        move |j: &JsonValue, path: &Path<'_>| {
            if let JsonValue::Number(raw) = j {
                return decode_error(
                    path,
                    format!("expected an object, got the number {}", api_number_text(raw)),
                );
            }
            let JsonValue::Object(kvs) = j else {
                return expected(path, "an object", Some(j));
            };
            // Lean's decoder walks the object's entries in key order (its
            // objects are TreeMaps), so the first bad entry is the first in
            // that order, not the text's; sort before decoding any of them.
            let mut entries: Vec<&(String, JsonValue)> = kvs.iter().collect();
            entries.sort_by(|a, b| a.0.cmp(&b.0));
            let mut es = Vec::with_capacity(entries.len());
            for (k, x) in entries {
                es.push((k.clone(), d.decode_at(x, &Path::Key(path, k.as_str()))?));
            }
            Ok(es.into_iter().collect())
        },
    )
}

/// An API value's text, parsed: the canonical parser's grammar and messages, but
/// a repeated key keeps its last value (in the first one's place, as JavaScript's
/// `JSON.parse` does), and a number keeps its literal (`api_whole` reads it).
pub fn api_parse_json(text: &str) -> Result<JsonValue, DecodeError> {
    let mut p = JsonParser { s: text.as_bytes(), i: 0 };
    p.ws();
    let v = p.api_value()?;
    p.ws();
    if p.i != p.s.len() {
        return p.fail("trailing input");
    }
    Ok(v)
}

/// An array or object being parsed by `api_value`; an object's keys are
/// indexed, so that a repeated key finds its member.
enum ApiOpen {
    Array(Vec<JsonValue>),
    Object(Vec<(String, JsonValue)>, std::collections::HashMap<String, usize>, String),
}

impl JsonParser<'_> {
    /// A value, parsed as `value` does but for a repeated key (`api_parse_json`).
    fn api_value(&mut self) -> Result<JsonValue, DecodeError> {
        let mut open: Vec<ApiOpen> = Vec::new();
        loop {
            // a value starts here
            let mut v = match self.s.get(self.i) {
                None => return self.fail("unexpected end"),
                Some(b'n') => self.lit("null", JsonValue::Null)?,
                Some(b't') => self.lit("true", JsonValue::Bool(true))?,
                Some(b'f') => self.lit("false", JsonValue::Bool(false))?,
                Some(b'"') => JsonValue::Str(api_clean_units(self.string()?)),
                Some(b'[') => {
                    self.i += 1;
                    self.ws();
                    if self.s.get(self.i) == Some(&b']') {
                        self.i += 1;
                        JsonValue::Array(Vec::new())
                    } else {
                        open.push(ApiOpen::Array(Vec::new()));
                        continue;
                    }
                }
                Some(b'{') => {
                    self.i += 1;
                    self.ws();
                    if self.s.get(self.i) == Some(&b'}') {
                        self.i += 1;
                        JsonValue::Object(Vec::new())
                    } else {
                        let k = self.api_key()?;
                        open.push(ApiOpen::Object(Vec::new(), std::collections::HashMap::new(), k));
                        continue;
                    }
                }
                Some(_) => self.api_number()?,
            };
            // `v` is complete: a member of the innermost open array or object,
            // which may end here too
            loop {
                match open.last_mut() {
                    None => return Ok(v),
                    Some(ApiOpen::Array(xs)) => {
                        xs.push(v);
                        self.ws();
                        match self.s.get(self.i) {
                            Some(b',') => {
                                self.i += 1;
                                self.ws();
                                break;
                            }
                            Some(b']') => {
                                self.i += 1;
                                let Some(ApiOpen::Array(xs)) = open.pop() else { unreachable!() };
                                v = JsonValue::Array(xs);
                            }
                            _ => return self.fail("expected , or ]"),
                        }
                    }
                    Some(ApiOpen::Object(kvs, at, k)) => {
                        let key = std::mem::take(k);
                        match at.get(&key) {
                            Some(&i) => kvs[i].1 = v,
                            None => {
                                at.insert(key.clone(), kvs.len());
                                kvs.push((key, v));
                            }
                        }
                        self.ws();
                        match self.s.get(self.i) {
                            Some(b',') => {
                                self.i += 1;
                                self.ws();
                                *k = self.api_key()?;
                                break;
                            }
                            Some(b'}') => {
                                self.i += 1;
                                let Some(ApiOpen::Object(kvs, ..)) = open.pop() else { unreachable!() };
                                v = JsonValue::Object(kvs);
                            }
                            _ => return self.fail("expected , or }"),
                        }
                    }
                }
            }
        }
    }

    /// A number, as `number` does but with Lean's exponent cap: a positive
    /// exponent over 100000 is refused as Lean's parser refuses it.
    fn api_number(&mut self) -> Result<JsonValue, DecodeError> {
        let start = self.i;
        if self.s.get(self.i) == Some(&b'-') {
            self.i += 1;
        }
        match self.s.get(self.i) {
            Some(b'0') => self.i += 1,
            Some(b'1'..=b'9') => {
                self.digits();
            }
            _ => return self.fail("unexpected character"),
        }
        if self.s.get(self.i) == Some(&b'.') {
            self.i += 1;
            if self.digits() == 0 {
                return self.fail("expected a digit");
            }
        }
        if matches!(self.s.get(self.i), Some(b'e' | b'E')) {
            self.i += 1;
            let neg = matches!(self.s.get(self.i), Some(b'-'));
            if matches!(self.s.get(self.i), Some(b'+' | b'-')) {
                self.i += 1;
            }
            let exp_start = self.i;
            if self.digits() == 0 {
                return self.fail("expected a digit");
            }
            if !neg {
                let digits = std::str::from_utf8(&self.s[exp_start..self.i])
                    .unwrap_or("")
                    .trim_start_matches('0');
                if digits.len() > 6 || (digits.len() == 6 && digits > "100000") {
                    let offset = std::str::from_utf8(&self.s[..self.i])
                        .map(|t| t.chars().count())
                        .unwrap_or(self.i);
                    return decode_error(
                        &Path::Text("$"),
                        format!("not JSON: offset {offset}: exponent too large"),
                    );
                }
            }
        }
        let raw = std::str::from_utf8(&self.s[start..self.i]).unwrap_or("0");
        Ok(JsonValue::Number(raw.to_string()))
    }

    /// An object's key and its `:`, up to the value (`key`, without the
    /// duplicate check).
    fn api_key(&mut self) -> Result<String, DecodeError> {
        if self.s.get(self.i) != Some(&b'"') {
            return self.fail("expected a key");
        }
        let k = String::from_utf16_lossy(&self.string()?);
        self.ws();
        if self.s.get(self.i) != Some(&b':') {
            return self.fail("expected :");
        }
        self.i += 1;
        self.ws();
        Ok(k)
    }
}

/// UTF-16 units with each lone surrogate as U+FFFD, as Lean's parser reads
/// it; a valid pair stays. (Object keys already get this from
/// `from_utf16_lossy` in `api_key`.)
fn api_clean_units(units: Vec<u16>) -> Vec<u16> {
    let mut out: Vec<u16> = Vec::with_capacity(units.len());
    let mut i = 0;
    while i < units.len() {
        let u = units[i];
        if (0xD800..0xDC00).contains(&u) && i + 1 < units.len() && (0xDC00..0xE000).contains(&units[i + 1]) {
            out.push(u);
            out.push(units[i + 1]);
            i += 2;
        } else if (0xD800..0xE000).contains(&u) {
            out.push(0xFFFD);
            i += 1;
        } else {
            out.push(u);
            i += 1;
        }
    }
    out
}

/// A value from API JSON text with an API codec (`<t>_api_codec()`); the error
/// names the JSON path of the first malformed value, as `Codec::decode` does.
pub fn api_decode<T: 'static>(c: &Codec<T>, text: &str) -> Result<T, DecodeError> {
    (c.dec)(&api_parse_json(text)?, &Path::Text("$"))
}

/// Member `key` of object `o` in the API encoding: as `decode_field`, but a
/// missing member reads as `null` when its type's encoding can be `null` (an
/// `Option` or `Unit`, docs/proposals/api-json.md).
pub fn api_decode_field<T: 'static>(o: &[(String, JsonValue)], path: &Path<'_>, key: &str, c: &Codec<T>) -> Result<T, DecodeError> {
    match member_of(o, key) {
        Some(v) => c.decode_at(v, &Path::Key(path, key)),
        None if c.nullable => c.decode_at(&JsonValue::Null, &Path::Key(path, key)),
        None => decode_error(path, format!("missing field \"{key}\"")),
    }
}

fn api_expected<T>(path: &Path<'_>, what: &str, raw: &str) -> Result<T, DecodeError> {
    decode_error(path, format!("expected {what}, got the number {}", api_number_text(raw)))
}

/// `c` with a number refused in Lean's words: wherever the canonical codec's
/// error would name the number as JS writes it, the API codec names it as
/// Lean writes it. `what` is what the API decoder expects there. Every
/// non-number goes to `c` unchanged.
fn api_wrap<T: 'static>(c: Codec<T>, what: &'static str) -> Codec<T> {
    let nullable = c.nullable;
    let d = c.clone();
    let codec = Codec::new(
        move |v: &T, out: &mut String| c.encode_into(v, out),
        move |j: &JsonValue, path: &Path<'_>| {
            if let JsonValue::Number(raw) = j {
                return api_expected(path, what, raw);
            }
            d.decode_at(j, path)
        },
    );
    if nullable { codec.with_nullable() } else { codec }
}

/// `Nat` in the API encoding: a string of digits.
#[cfg(feature = "bigint")]
pub fn api_nat_codec() -> Codec<Nat> {
    api_wrap(nat_codec(), "a Nat as a string of decimal digits")
}

/// `Int` in the API encoding: a string of digits.
#[cfg(feature = "bigint")]
pub fn api_int_codec() -> Codec<Int> {
    api_wrap(int_codec(), "an Int as a string of decimal digits")
}

/// `UInt64` in the API encoding (the widths the API number codecs cover
/// aside): a string of digits.
pub fn api_uint64_codec() -> Codec<u64> {
    api_wrap(uint64_codec(), "a UInt64 as a string of decimal digits")
}

/// `Int8` in the API encoding.
pub fn api_sint8_codec() -> Codec<i8> {
    api_wrap(sint8_codec(), "an Int8 as a string of decimal digits")
}

/// `Int16` in the API encoding.
pub fn api_sint16_codec() -> Codec<i16> {
    api_wrap(sint16_codec(), "an Int16 as a string of decimal digits")
}

/// `Int32` in the API encoding.
pub fn api_sint32_codec() -> Codec<i32> {
    api_wrap(sint32_codec(), "an Int32 as a string of decimal digits")
}

/// `Int64` in the API encoding.
pub fn api_sint64_codec() -> Codec<i64> {
    api_wrap(sint64_codec(), "an Int64 as a string of decimal digits")
}

/// `Bool` in the API encoding.
pub fn api_bool_codec() -> Codec<bool> {
    api_wrap(bool_codec(), "a boolean")
}

/// `Unit` in the API encoding: `null`, a number named as Lean writes it.
pub fn api_unit_codec() -> Codec<()> {
    api_wrap(unit_codec(), "null")
}

/// `String` in the API encoding.
pub fn api_string_codec() -> Codec<String> {
    api_wrap(string_codec(), "a string")
}

/// `Char` in the API encoding.
pub fn api_char_codec() -> Codec<char> {
    api_wrap(char_codec(), "a string of one character")
}

/// `Float` in the API encoding.
pub fn api_float_codec() -> Codec<f64> {
    api_wrap(float_codec(), "a Float (its IEEE-754 bits as \"0x\" and 16 hex digits)")
}

/// `Fin` in the API encoding.
#[cfg(feature = "bigint")]
pub fn api_fin_codec(bound: &'static str) -> Codec<Nat> {
    api_wrap(fin_codec(bound), "a Nat as a string of decimal digits")
}

/// `List α` / `Array α` in the API encoding, over `a`'s API codec.
pub fn api_list_codec<A: 'static>(a: Codec<A>) -> Codec<List<A>> {
    api_wrap(list_codec(a), "an array")
}

/// `Vector α n` in the API encoding, over `a`'s API codec.
pub fn api_vector_codec<A: 'static>(a: Codec<A>, n: usize) -> Codec<List<A>> {
    api_wrap(vector_codec(a, n), "an array")
}

/// `Option α` in the API encoding, over `a`'s API codec: a number for a
/// non-nullable `a` goes to `a` (named as `a` names it, Lean's option
/// decoder's too); for a nullable `a` it is refused as Lean's does.
pub fn api_option_codec<A: 'static>(a: Codec<A>) -> Codec<Option<A>> {
    if a.nullable {
        api_wrap(option_codec(a), "an object {\"some\": ...}")
    } else {
        option_codec(a)
    }
}

/// `Except ε α` in the API encoding, over the API codecs.
pub fn api_except_codec<E: 'static, A: 'static>(e: Codec<E>, a: Codec<A>) -> Codec<Result<A, E>> {
    api_wrap(except_codec(e, a), "an object {\"ok\": ...} or {\"error\": ...}")
}

/// `α × β` in the API encoding, over the API codecs.
pub fn api_prod_codec<A: 'static, B: 'static>(a: Codec<A>, b: Codec<B>) -> Codec<(A, B)> {
    api_wrap(prod_codec(a, b), "an array of 2 elements")
}

/// `Std.HashMap` over non-string keys in the API encoding.
pub fn api_map_codec<K: Ord + 'static, V: 'static>(k: Codec<K>, v: Codec<V>) -> Codec<Map<K, V>> {
    api_wrap(map_codec(k, v), "an array")
}

/// `Std.HashSet` in the API encoding.
pub fn api_set_codec<K: Ord + 'static>(k: Codec<K>) -> Codec<Map<K, ()>> {
    api_wrap(set_codec(k), "an array")
}

/// `Std.TreeMap` in the API encoding.
pub fn api_tree_map_codec<K: Ord + Clone + 'static, V: Clone + 'static>(k: Codec<K>, v: Codec<V>) -> Codec<TreeMap<K, V>> {
    api_wrap(tree_map_codec(k, v), "an array")
}

/// `Std.TreeSet` in the API encoding.
pub fn api_tree_set_codec<K: Ord + Clone + 'static>(k: Codec<K>) -> Codec<TreeMap<K, ()>> {
    api_wrap(tree_set_codec(k), "an array")
}

/// `decode_object` in the API encoding: a number is refused in Lean's words.
pub fn api_decode_object<'a>(j: &'a JsonValue, path: &Path<'_>, what: &str) -> Result<&'a [(String, JsonValue)], DecodeError> {
    if let JsonValue::Number(raw) = j {
        return api_expected(path, what, raw);
    }
    decode_object(j, path, what)
}

/// `decode_enum` in the API encoding: a number is refused in Lean's words.
pub fn api_decode_enum(j: &JsonValue, path: &Path<'_>, ty: &str, tags: &[&str]) -> Result<usize, DecodeError> {
    if let JsonValue::Number(raw) = j {
        return api_expected(path, &constructors(ty, tags), raw);
    }
    decode_enum(j, path, ty, tags)
}

/// `decode_tag` in the API encoding: a number tag is refused in Lean's words.
pub fn api_decode_tag(o: &[(String, JsonValue)], path: &Path<'_>, ty: &str, tags: &[&str]) -> Result<usize, DecodeError> {
    if let Some(JsonValue::Number(raw)) = member_of(o, "tag") {
        return api_expected(&Path::Key(path, "tag"), &constructors(ty, tags), raw);
    }
    decode_tag(o, path, ty, tags)
}
