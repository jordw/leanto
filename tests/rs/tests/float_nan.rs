//! `Float.sqrt` and `Float.floor` on host values whose NaN keeps the sign bit
//! the hardware gave it, unless the runtime canonicalises it (runtime/rs/rt.rs
//! `canon`). Expected values are Lean's (tests/vectors/floatnan.json, from
//! tests/vectors/FloatNaN.lean). The optimiser once removed `canon` around
//! `sqrt`, so x86-64 returned 0xfff8000000000000 (the default NaN); the bits
//! here are read at run time, so nothing is folded at compile time.

use fixtures::fixtures::float::{floor, sqrt};
use leanto_rs_tests::{s, vectors};

#[test]
fn float_nan_sign_from_runtime_values() {
    let v = vectors("floatnan.json");
    let cases = v.as_array().expect("an array");
    assert!(cases.len() >= 10);
    for c in cases {
        let bits: u64 = s(c, "bits").parse().expect("bits");
        // the raw host value: a NaN keeps whatever sign the host gave it
        let x = f64::from_bits(bits);
        let want_sqrt: u64 = s(c, "sqrt").parse().expect("sqrt");
        let want_floor: u64 = s(c, "floor").parse().expect("floor");
        assert_eq!(sqrt(x).to_bits(), want_sqrt, "sqrt of {bits:#018x}");
        assert_eq!(floor(x).to_bits(), want_floor, "floor of {bits:#018x}");
    }
}
