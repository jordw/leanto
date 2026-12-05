//! Closures built in loops, 300,000 iterations (audit/rs R5): the generated
//! functions are loops in Rust (`Leanto.IR.tailLoops`), not recursions that
//! overflow the stack. Lean's results: tests/vectors/loopclosures.json
//! (tests/vectors/LoopClosures.lean). Run on a 2 MiB thread, as in thread
//! pools, so a recursion would fail here.

use fixtures::fixtures::cases::run;
use leanto_rs_tests::vectors;

#[test]
fn loop_closures_run_as_loops() {
    let v = vectors("loopclosures.json");
    let cases = v.as_array().unwrap().clone();
    assert_eq!(cases.len(), 3);
    std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(move || {
            for c in &cases {
                let s = |k: &str| c[k].as_str().unwrap().to_string();
                assert_eq!(run(s("which"), s("arg")), s("result"), "{}({:?})", s("which"), s("arg"));
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
