//! A state structure updated in a loop (Fixtures/Updates.lean) must update
//! its maps and lists in place: a field cloned while its structure still
//! held it made every copy-on-write update copy the whole collection, and
//! `acc ++ [x]` went through Lean's `List.appendTR`. Both were quadratic;
//! 50,000 steps then take minutes, and milliseconds when linear. The bound
//! is loose so that a slow CI machine (and a debug build) passes. The
//! results are Lean's, replayed in every language
//! (Fixtures/Replay/Updates.lean).

use std::time::{Duration, Instant};

use fixtures::fixtures::updates::{append_all, claim_all, record_all};
use fixtures::rt::Nat;

const N: u64 = 50_000;
const BOUND: Duration = Duration::from_secs(10);

fn timed(name: &str, f: impl FnOnce() -> Nat) {
    let t = Instant::now();
    std::hint::black_box(f());
    let took = t.elapsed();
    assert!(took < BOUND, "{name}({N}) took {took:?}: an update copies its collection");
}

#[test]
fn a_field_updated_in_a_loop_is_not_copied() {
    timed("claim_all", || claim_all(&Nat::from(N)));
}

#[test]
fn a_nested_field_updated_in_a_loop_is_not_copied() {
    timed("record_all", || record_all(&Nat::from(N)));
}

#[test]
fn appending_one_element_at_a_time_is_linear() {
    timed("append_all", || append_all(&Nat::from(N)));
}
