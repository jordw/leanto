//! Host code may keep the values it passes to generated functions: those
//! are never updated in place (Leanto/Own.lean, "The boundary with host
//! code"; port of tests/ts/ownership.test.ts). Rust passes values, so a
//! clone kept by the host shares its arrays until one side changes them.

use fixtures::fixtures::aliasing::{Hold, hold_run, hold_step};
use fixtures::rt::{List, Nat};
use leanto_rs_tests::nats;

fn input() -> Hold {
    Hold {
        log: nats(&[1]),
        tags: ["t".to_string()].into_iter().collect::<List<String>>(),
        n: Nat::from(0u64),
    }
}

#[test]
fn values_the_host_passes_are_not_updated_in_place() {
    let h = input();
    let a = hold_run(h.clone(), Nat::from(3u64));
    let b = hold_run(h.clone(), Nat::from(3u64));
    assert_eq!(h, input());
    assert_eq!(a, b);
    let c = hold_step(a.clone(), Nat::from(9u64));
    assert_eq!(a, b);
    assert_eq!(hold_step(a.clone(), Nat::from(9u64)), c);
    assert_eq!(hold_step(h.clone(), Nat::from(9u64)), hold_step(input(), Nat::from(9u64)));
    assert_eq!(h, input());
}
