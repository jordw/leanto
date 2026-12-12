//! What host code sees of the generated Rust for Examples/ and
//! Fixtures/Spike.lean. Results are Lean's, replayed in every language
//! (Fixtures/Replay/Cart.lean, Fixtures/Replay/Spike.lean); this file checks
//! only what a replayed case cannot.

use fixtures::fixtures::spike::{last_or, sum_acc};
use fixtures::rt::{List, Nat};

#[test]
fn self_tail_recursion_over_a_host_built_list_runs_as_a_loop() {
    // 10^6 elements: a loop that copied the tail each step would never
    // finish, and recursion would overflow the stack
    let xs: List<Nat> = (0..1_000_000u64).map(Nat::from).collect();
    std::hint::black_box(sum_acc(&xs, Nat::from(0)));
    std::hint::black_box(last_or(Nat::from(0), &xs));
}
