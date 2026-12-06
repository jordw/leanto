//! Fixtures/LeanCompare.lean (audit/rs R8): a type's Rust `Ord` is Lean's
//! `compare` only when Lean proves it agrees with `==` (`Score`); a coarser
//! `compare` (`Job`, by priority alone) or one over a hand-written `==`
//! (`Tag`) gives no `Ord`, and `lean_compare` sorts as Lean does. Expected
//! values are Lean's (tests/vectors/leancompare.json, from
//! tests/vectors/LeanCompare.lean).

use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::fmt::Debug;

use fixtures::fixtures::lean_compare::{
    Job, Queue, Score, Tag, job_compare, jobs, mk_queue, score_compare, scores, sorted_jobs, tag_compare, tags,
};
use fixtures::lean::Ordering as LeanOrdering;
use fixtures::rt::{List, Nat};
use leanto_rs_tests::vectors;
use serde_json::Value;

fn vec_of<T: Clone>(xs: List<T>) -> Vec<T> {
    xs.iter().cloned().collect()
}

fn ordering(s: &str) -> Ordering {
    match s {
        "lt" => Ordering::Less,
        "eq" => Ordering::Equal,
        "gt" => Ordering::Greater,
        _ => panic!("{s}"),
    }
}

fn from_lean(o: LeanOrdering) -> Ordering {
    match o {
        LeanOrdering::Lt => Ordering::Less,
        LeanOrdering::Eq => Ordering::Equal,
        LeanOrdering::Gt => Ordering::Greater,
    }
}

/// `==`, `lean_compare` and the generated `compare` as Lean's; sorting with
/// `lean_compare` (stable) gives Lean's stable sort, value for value.
fn check<T: PartialEq + Clone + Debug>(
    what: &str,
    xs: &[T],
    v: &Value,
    lean_compare: impl Fn(&T, &T) -> Ordering,
    generated: impl Fn(&T, &T) -> Ordering,
) {
    for (i, a) in xs.iter().enumerate() {
        for (j, b) in xs.iter().enumerate() {
            assert_eq!(a == b, v["eq"][i][j].as_bool().unwrap(), "{what}: {a:?} == {b:?}");
            let want = ordering(v["cmp"][i][j].as_str().unwrap());
            assert_eq!(lean_compare(a, b), want, "{what}: {a:?} lean_compare {b:?}");
            assert_eq!(generated(a, b), want, "{what}: generated compare {a:?} {b:?}");
        }
    }
    let mut sorted = xs.to_vec();
    sorted.sort_by(&lean_compare);
    let lean: Vec<T> = v["sorted"].as_array().unwrap().iter().map(|i| xs[i.as_u64().unwrap() as usize].clone()).collect();
    assert_eq!(sorted, lean, "{what}: sorted");
}

/// Compiles only when `T` has no `Ord` (two impls apply when it has one).
macro_rules! assert_not_ord {
    ($t:ty) => {{
        trait NotOrd<A> {
            fn check() {}
        }
        impl<T: ?Sized> NotOrd<()> for T {}
        impl<T: ?Sized + Ord> NotOrd<u8> for T {}
        <$t as NotOrd<_>>::check();
    }};
}

#[test]
fn lawful_compare_is_ord() {
    let v = vectors("leancompare.json");
    let xs = vec_of(scores());
    check("Score", &xs, &v["scores"], Score::lean_compare, |a, b| from_lean(score_compare(&a.clone(), &b.clone())));
    for (i, a) in xs.iter().enumerate() {
        for (j, b) in xs.iter().enumerate() {
            let want = ordering(v["scores"]["cmp"][i][j].as_str().unwrap());
            assert_eq!(a.cmp(b), want, "Score: {a:?} cmp {b:?}");
            assert_eq!(a < b, want == Ordering::Less);
        }
    }
    let mut sorted = xs.clone();
    sorted.sort();
    let mut by = xs.clone();
    by.sort_by(Score::lean_compare);
    assert_eq!(sorted, by);
    let set: BTreeSet<Score> = xs.iter().cloned().collect();
    assert_eq!(set.len(), 5);
}

#[test]
fn coarser_compare_is_not_ord() {
    let v = vectors("leancompare.json");
    let js = vec_of(jobs());
    check("Job", &js, &v["jobs"], Job::lean_compare, |a, b| from_lean(job_compare(&a.clone(), &b.clone())));
    // the generated `mergeSort` agrees too
    let mut sorted = js.clone();
    sorted.sort_by(Job::lean_compare);
    assert_eq!(sorted, vec_of(sorted_jobs()));
    let ts = vec_of(tags());
    check("Tag", &ts, &v["tags"], Tag::lean_compare, |a, b| from_lean(tag_compare(a.clone(), b.clone())));
    assert_not_ord!(Job);
    assert_not_ord!(Tag);
    // a type holding a `Job` has no derived `Ord` either
    assert_not_ord!(Queue);
    let q = mk_queue(js[0].clone());
    assert_eq!(q.size, Nat::from(1u64));
    assert!(q == q.clone());
}
