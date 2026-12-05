//! Fixtures/Cases.lean, replayed by name (port of tests/ts/cases.test.ts):
//! `run(which, arg)` must give Lean's result for every case in
//! tests/vectors/cases.json.

use fixtures::fixtures::cases::run;
use fixtures::fixtures::tree_rec::{
    b_tree_depth, b_tree_left_path, b_tree_right_path, b_tree_size, b_tree_sum, is_even, term_eval,
    term_sum_to,
};
use fixtures::rt::{List, Nat};
use leanto_rs_tests::vectors;

#[test]
fn named_cases_reproduce_lean() {
    // The `rec.*` cases clone and drop trees 100,000 deep, and Rust's derived
    // `Clone` and `Drop` of a `Box`ed tree recurse (docs/limitations.md): run
    // them on a thread with a large stack. The generated functions themselves
    // need none (below).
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

/// Lean's result for `which(arg)` in cases.json, as `key=value` fields.
fn lean_fields(which: &str, arg: &str) -> std::collections::HashMap<String, String> {
    let v = vectors("cases.json");
    let c = v.as_array().unwrap().iter().find(|c| c["which"] == which && c["arg"] == arg).unwrap();
    c["result"].as_str().unwrap().split(' ')
        .filter_map(|kv| kv.split_once('=').map(|(k, v)| (k.to_string(), v.to_string())))
        .collect()
}

/// Tree and mutual recursion 100,000 and 1,000,000 deep on a test thread's
/// default stack (2 MiB): each function consumes its tree, freeing it node
/// by node, so nothing recurses. Expected values: Lean's, from cases.json.
#[test]
fn deep_recursion_needs_no_stack() {
    let n = || Nat::from(100_000u64);
    let left = lean_fields("rec.left", "100000");
    let right = lean_fields("rec.right", "100000");
    assert_eq!(b_tree_size(b_tree_left_path(n())).to_string(), left["size"]);
    assert_eq!(b_tree_depth(b_tree_left_path(n())).to_string(), left["depth"]);
    assert_eq!(b_tree_sum(b_tree_right_path(n())).to_string(), right["sum"]);
    let sum_to = lean_fields("rec.sumTo", "100000");
    assert_eq!(term_eval(List::new(), term_sum_to(n())).to_string(), sum_to["eval"]);
    let even = lean_fields("rec.evenOdd", "1000000");
    assert_eq!(is_even(Nat::from(1_000_000u64)).to_string(), even["even"]);
}
