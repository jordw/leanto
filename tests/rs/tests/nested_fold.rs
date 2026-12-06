//! Fixtures.NestedFold: lists built by `::` in folds and loops nested in one
//! another (Leanto/InPlace.lean in the other languages). check_at(w, n) for
//! every case of tests/vectors/nestedfold.json (Lean's results,
//! tests/vectors/NestedFold.lean) must equal Lean's.

use fixtures::fixtures::nested_fold::check_at;
use leanto_rs_tests::vectors;

#[test]
fn nested_folds_agree_with_lean() {
    let v = vectors("nestedfold.json");
    let cases = v["cases"].as_array().expect("an array");
    assert!(!cases.is_empty());
    for c in cases {
        let (w, n, want) = (c["w"].as_str().unwrap(), c["n"].as_str().unwrap(), c["result"].as_str().unwrap());
        let n: u64 = n.parse().expect("a number");
        assert_eq!(check_at(w, n), want, "{w} {n}");
    }
}
