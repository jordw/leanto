use std::cell::Cell;

use callbacks::rt::{Int, Nat};
use callbacks::tests::fixtures::small::fixtures::callbacks::{combine, iterate, label, pick, shift, sum_mapped, twice};

// the functions of CallbacksCheck, each counting its calls; the same lines as Answers.lean
fn u(x: &Nat) -> u64 {
    x.to_u64().unwrap()
}

fn main() {
    let calls = Cell::new(0u32);
    let report = |what: &str, value: String| {
        println!("{what} {value} calls {}", calls.get());
        calls.set(0);
    };
    let n = Nat::from;
    let f = |x: Nat| { calls.set(calls.get() + 1); n(3 * u(&x) + 1) };
    let g = |a: Nat, b: Nat| { calls.set(calls.get() + 1); n(10 * u(&a) + u(&b)) };
    let even = |x: Nat| { calls.set(calls.get() + 1); u(&x) % 2 == 0 };
    let name = |x: Nat| { calls.set(calls.get() + 1); format!("n{}", u(&x)) };
    let neg = |x: Int| { calls.set(calls.get() + 1); Int::from(7 - x.to_i64().unwrap()) };
    report("twice", twice(&f, n(5)).to_string());
    report("combine", combine(&g, n(2), n(3)).to_string());
    report("pick", format!("{}{}", pick(&even, n(4), n(7)), pick(&even, n(5), n(7))));
    report("label", label(&name, n(12)));
    report("sumMapped", sum_mapped(&f, vec![n(1), n(2), n(3), n(4)]).to_string());
    report("iterate", iterate(&f, n(4), n(1)).to_string());
    report("shift", shift(&neg, "v=".to_string(), Int::from(10)));
    report("shift negative", shift(&neg, "v=".to_string(), Int::from(30)));
}
