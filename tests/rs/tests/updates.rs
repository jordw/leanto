//! A state structure updated in a loop (Fixtures/Updates.lean) must update
//! its maps and lists in place: a field cloned while its structure still
//! held it made every copy-on-write update copy the whole collection, and
//! `acc ++ [x]` went through Lean's `List.appendTR`. Both were quadratic;
//! 50,000 steps then take minutes, and milliseconds when linear. The bound
//! is loose so that a slow CI machine (and a debug build) passes.

use std::time::{Duration, Instant};

use fixtures::fixtures::updates::{append_all, claim_all, record_all};
use fixtures::rt::Nat;

const N: u64 = 50_000;
const BOUND: Duration = Duration::from_secs(10);

fn timed(name: &str, f: impl FnOnce() -> Nat, expect: u64) {
    let t = Instant::now();
    let r = f();
    let took = t.elapsed();
    assert_eq!(r, Nat::from(expect), "{name}");
    assert!(took < BOUND, "{name}({N}) took {took:?}: an update copies its collection");
}

#[test]
fn a_field_updated_in_a_loop_is_not_copied() {
    // half the keys repeat: 25,001 claims, each also in `owners`
    timed("claim_all", || claim_all(&Nat::from(N)), 2 * (N / 2 + 1));
}

#[test]
fn a_nested_field_updated_in_a_loop_is_not_copied() {
    timed("record_all", || record_all(&Nat::from(N)), 2 * N);
}

#[test]
fn appending_one_element_at_a_time_is_linear() {
    timed("append_all", || append_all(&Nat::from(N)), N);
}
