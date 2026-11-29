//! `rt::List` is copy-on-write: a list that reaches an update by moves alone
//! is updated in place, the way Lean reuses an unshared array (docs/findings.md
//! "Accumulators are O(n²) on immutable arrays", fixed for this backend).

use std::sync::Arc;
use std::time::{Duration, Instant};

use fixtures::init::data::list::impl_::list_take_while_tr;
use fixtures::rt::{List, Nat};

fn timed<T>(f: impl FnOnce() -> T) -> (T, Duration) {
    let t = Instant::now();
    let r = f();
    (r, t.elapsed())
}

/// `xs := xs.push i` for `n` steps, as generated loops do.
fn push_loop(n: u64) -> List<Nat> {
    let mut xs = List::new();
    for i in 0..n {
        xs = xs.push(Nat::from(i));
    }
    xs
}

#[test]
fn a_push_loop_of_a_million_elements_is_linear() {
    let (small, t1) = timed(|| push_loop(100_000));
    let (big, t2) = timed(|| push_loop(1_000_000));
    assert_eq!(small.len(), 100_000);
    assert_eq!(big.len(), 1_000_000);
    assert_eq!(big[999_999], Nat::from(999_999));
    // quadratic would be 100x slower for 10x the elements, and take minutes
    assert!(t2 < t1 * 40 + Duration::from_millis(50), "{t1:?} vs {t2:?}");
    assert!(t2 < Duration::from_secs(5), "{t2:?}");
}

#[test]
fn shared_lists_are_copied_not_mutated() {
    let xs = push_loop(3);
    let ys = xs.clone().push(Nat::from(9));
    assert_eq!(xs.len(), 3);
    assert_eq!(ys.len(), 4);
    let zs = List::cons(Nat::from(7), xs.clone());
    assert_eq!(zs[0], Nat::from(7));
    assert_eq!(xs[0], Nat::from(0));
}

#[test]
fn generated_cons_accumulator_loops_are_linear() {
    // `List.takeWhileTR` (translated from Lean): a loop that builds the
    // result with `x :: acc`, then reverses it, O(1) per step on an unshared
    // deque (`++` itself is the `list_append` primitive)
    let xs: List<Nat> = (0..1_000_000u64).map(Nat::from).collect();
    let (zs, t) = timed(|| list_take_while_tr(Arc::new(|x: Nat| x < 999_990u64), xs));
    assert_eq!(zs.len(), 999_990);
    assert_eq!(zs[999_989], Nat::from(999_989u64));
    assert_eq!(zs[0], Nat::from(0u64));
    assert!(t < Duration::from_secs(5), "{t:?}");
}
