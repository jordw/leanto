//! Fixtures.Batch14 (v0.4 plan item 14: HashMap.alter/modify, lambdas in an
//! array literal and returning lambdas, recursion through Option.map, fun (k, _),
//! subscripted locals, a field named out, a constructor named like its type):
//! summary(s, k) for every case of tests/vectors/batch14.json (Lean's results,
//! tests/vectors/Batch14.lean) must equal Lean's.

use fixtures::fixtures::batch14::summary;
use fixtures::rt::Nat;
use leanto_rs_tests::vectors;

#[test]
fn batch14_agrees_with_lean() {
    let v = vectors("batch14.json");
    for c in v["cases"].as_array().expect("an array") {
        let (s, k, want) = (c["s"].as_str().unwrap(), c["k"].as_str().unwrap(), c["result"].as_str().unwrap());
        let k = Nat::from(k.parse::<u64>().expect("a number"));
        assert_eq!(summary(s, k.clone()), want, "{s} {k}");
    }
}
