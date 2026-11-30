//! Fixtures/Cases.lean, replayed by name (port of tests/ts/cases.test.ts):
//! `run(which, arg)` must give Lean's result for every case in
//! tests/vectors/cases.json.

use fixtures::fixtures::cases::run;
use leanto_rs_tests::vectors;

#[test]
fn named_cases_reproduce_lean() {
    let v = vectors("cases.json");
    for c in v.as_array().unwrap() {
        let s = |k: &str| c[k].as_str().unwrap().to_string();
        assert_eq!(run(s("which"), s("arg")), s("result"), "{}({:?})", s("which"), s("arg"));
    }
}
