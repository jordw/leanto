use std::cell::Cell;
use std::fmt::Display;

use callbacks_decide::rt::Nat;
use callbacks_decide::tests::fixtures::small::fixtures::callbacks_decide::{at_least, count, same, within};

// the functions of Answers.lean, each counting its calls; the same lines
fn main() {
    let calls = Cell::new(0u32);
    let report = |what: &str, value: &dyn Display| {
        println!("{what} {value} calls {}", calls.get());
        calls.set(0);
    };
    let n = Nat::from;
    let score = |x: Nat| { calls.set(calls.get() + 1); n(3 * x.to_u64().unwrap() + 1) };
    let name = |x: Nat| { calls.set(calls.get() + 1); format!("n{x}") };
    report("atLeast", &at_least(&score, &n(10), n(3)));
    report("atLeast not", &at_least(&score, &n(11), n(3)));
    report("within", &within(&score, &n(4), &n(9), n(1), n(3)));
    report("within not", &within(&score, &n(5), &n(9), n(1), n(3)));
    report("same", &same(&name, n(12), "n12"));
    report("same not", &same(&name, n(12), "n1"));
    report("count", &count(&score, &n(5), vec![n(1), n(2), n(3), n(4)]));
}
