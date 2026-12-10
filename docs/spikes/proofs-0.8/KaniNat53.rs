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

#[cfg(kani)]
#[kani::proof]
fn div_i53_euclid() {
    let a: i64 = kani::any();
    let b: i64 = kani::any();
    kani::assume(a >= -(MAX53 as i64) && a <= MAX53 as i64);
    kani::assume(b >= -(MAX53 as i64) && b <= MAX53 as i64);
    kani::assume(b != 0);
    let q = div_i53(a, b) as i128;
    let r = a as i128 - b as i128 * q;
    assert!(r >= 0 && r < (b as i128).abs());
}

#[cfg(kani)]
#[kani::proof]
fn mod_i53_euclid() {
    let a: i64 = kani::any();
    let b: i64 = kani::any();
    kani::assume(a >= -(MAX53 as i64) && a <= MAX53 as i64);
    kani::assume(b >= -(MAX53 as i64) && b <= MAX53 as i64);
    kani::assume(b != 0);
    let r = mod_i53(a, b) as i128;
    let q = div_i53(a, b) as i128;
    assert!(a as i128 == b as i128 * q + r);
    assert!(r >= 0 && r < (b as i128).abs());
}

#[cfg(kani)]
#[kani::proof]
fn add_i53_spec() {
    let a: i64 = kani::any();
    let b: i64 = kani::any();
    kani::assume(a >= -(MAX53 as i64) && a <= MAX53 as i64);
    kani::assume(b >= -(MAX53 as i64) && b <= MAX53 as i64);
    let s = a as i128 + b as i128;
    let expect = s.clamp(-(MAX53 as i128), MAX53 as i128) as i64;
    assert!(add_i53(a, b) == expect);
}
