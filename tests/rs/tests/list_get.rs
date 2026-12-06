//! Fixtures.ListGet (`xs[i]?` on a List, once an O(i)
//! loop): summary(s, k) for every case of
//! tests/vectors/listget.json, computed by Lean with the library functions
//! (tests/vectors/ListGet.lean), must equal Lean's result.

use fixtures::fixtures::list_get::summary;
use fixtures::rt::Nat;
use leanto_rs_tests::vectors;

#[test]
fn list_lookups_agree_with_lean() {
    let cases = vectors("listget.json");
    for c in cases.as_array().expect("an array") {
        let (s, k, want) = (c["s"].as_str().unwrap(), c["k"].as_str().unwrap(), c["result"].as_str().unwrap());
        let k = Nat::from(k.parse::<u64>().expect("a number"));
        assert_eq!(summary(s, k.clone()), want, "{s} {k}");
    }
}
