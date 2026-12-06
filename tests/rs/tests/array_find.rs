//! Fixtures.ArrayFind (Array.find?, findSome?, findRev?, findSomeRev?, once
//! rejected as "types as values"): summary(s, k) for every case of
//! tests/vectors/arrayfind.json, computed by Lean with the library functions
//! (tests/vectors/ArrayFind.lean), must equal Lean's result.

use fixtures::fixtures::array_find::summary;
use fixtures::rt::Nat;
use leanto_rs_tests::vectors;

#[test]
fn array_searches_agree_with_lean() {
    let cases = vectors("arrayfind.json");
    for c in cases.as_array().expect("an array") {
        let (s, k, want) = (c["s"].as_str().unwrap(), c["k"].as_str().unwrap(), c["result"].as_str().unwrap());
        let k = Nat::from(k.parse::<u64>().expect("a number"));
        assert_eq!(summary(s.to_string(), k.clone()), want, "{s} {k}");
    }
}
