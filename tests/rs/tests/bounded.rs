//! `Nat53`/`Int53` given host values past their bound (audit R9): every
//! case of tests/vectors/bounded.json (Lean's definitions on the values as
//! given, saturated: tests/vectors/Bounded.lean) through the generated
//! `n53_ops`/`i53_ops`, without an overflow (a panic in a debug build).

use fixtures::fixtures::bounded::{i53_ops, n53_ops};
use leanto_rs_tests::{s, vectors};

#[test]
fn past_the_bound() {
    let v = vectors("bounded.json");
    let cases = v.as_array().expect("an array");
    assert!(cases.len() > 100);
    for c in cases {
        let args: Vec<&str> = c["args"].as_array().unwrap().iter().map(|a| a.as_str().unwrap()).collect();
        let got = match s(c, "fn") {
            "n53Ops" => n53_ops(args[0].parse().unwrap(), args[1].parse().unwrap()),
            "i53Ops" => i53_ops(args[0].parse().unwrap(), args[1].parse().unwrap()),
            f => panic!("unknown fn {f}"),
        };
        assert_eq!(got, s(c, "result"), "{}({}, {})", s(c, "fn"), args[0], args[1]);
    }
}
