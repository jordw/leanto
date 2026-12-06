//! Fixtures/UIntCompare.lean: a `UIntN` as a `Nat` against a literal
//! (clippy's `cmp_owned` rejected the generated code; bin/test runs clippy
//! -D warnings over it). Expected values: tests/vectors/uintcompare.json.

use fixtures::fixtures::u_int_compare::{at_least, below16, big64, huge, is32};
use leanto_rs_tests::vectors;
use serde_json::Value;

fn cases(v: &Value, k: &str) -> Vec<(u64, bool)> {
    v[k].as_array().unwrap().iter().map(|c| (c[0].as_u64().unwrap(), c[1].as_bool().unwrap())).collect()
}

#[test]
fn uint_to_nat_against_literals() {
    let v = vectors("uintcompare.json");
    for (x, want) in cases(&v, "below16") {
        assert_eq!(below16(x as u16), want, "below16 {x}");
    }
    for (x, want) in cases(&v, "atLeast") {
        assert_eq!(at_least(x as u8), want, "atLeast {x}");
    }
    for (x, want) in cases(&v, "is32") {
        assert_eq!(is32(x as u32), want, "is32 {x}");
    }
    for (x, want) in cases(&v, "big64") {
        assert_eq!(big64(x), want, "big64 {x}");
    }
    for (x, want) in cases(&v, "huge") {
        assert_eq!(huge(x), want, "huge {x}");
    }
}
