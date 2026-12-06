//! Fixtures.Nat53Keys: maps and sets keyed by Nat53 and Int53 (the ids,
//! counts and times docs/guide.md recommends them for). summary(s, k) for
//! every case of tests/vectors/nat53keys.json (Lean's results,
//! tests/vectors/Nat53Keys.lean) must equal Lean's; and Lean's JSON of a
//! Store must decode and encode back to the same text.

use fixtures::fixtures::nat53_keys::{store_codec, summary};
use leanto_rs_tests::vectors;

#[test]
fn maps_keyed_by_nat53_agree_with_lean() {
    let v = vectors("nat53keys.json");
    for c in v["cases"].as_array().expect("an array") {
        let (s, k, want) = (c["s"].as_str().unwrap(), c["k"].as_str().unwrap(), c["result"].as_str().unwrap());
        let k: u64 = k.parse().expect("a number");
        assert_eq!(summary(s.to_string(), k), want, "{s} {k}");
    }
    for c in v["stores"].as_array().expect("an array") {
        let json = c["json"].as_str().unwrap();
        let st = store_codec().decode(json).expect("decodes");
        assert_eq!(store_codec().encode(&st), json);
    }
}
