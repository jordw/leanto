//! Fixtures/Cases.lean, replayed by name (port of tests/ts/cases.test.ts):
//! `run(which, arg)` must give Lean's result for every case in
//! tests/vectors/cases.json.

use fixtures::fixtures::cases::run;
use leanto_rs_tests::vectors;

#[test]
fn named_cases_reproduce_lean() {
    // The `rec.*` cases clone and drop trees 100,000 deep, and Rust's derived
    // `Clone` and `Drop` of a `Box`ed tree recurse (docs/limitations.md): run
    // them on a thread with a large stack. The generated functions recurse
    // too, once per level where Lean's does not call itself in tail position
    // (docs/limitations.md, "Recursion depth"): an overflow aborts the process.
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(|| {
            let v = vectors("cases.json");
            for c in v.as_array().unwrap() {
                let s = |k: &str| c[k].as_str().unwrap().to_string();
                assert_eq!(run(s("which"), s("arg")), s("result"), "{}({:?})", s("which"), s("arg"));
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
