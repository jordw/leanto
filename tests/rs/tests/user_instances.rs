//! Fixtures/UserInstances.lean (audit/rs R8): the generated types' `==`,
//! `lean_compare`, `Hash` (`HashSet`) and `Default` follow the Lean type's
//! own instances. Expected values are Lean's
//! (tests/vectors/userinstances.json, from tests/vectors/UserInstances.lean).

use std::cmp::Ordering;
use std::collections::HashSet;
use std::fmt::Debug;
use std::hash::Hash;

use fixtures::fixtures::user_instances::{
    Cfg, Color, Key, Rev, Shape, Tagged, Task, Wrap, cfg_at, color_eq, key_eq, keys, rev_compare, revs, shape_compare, shapes,
    tagged_eq, task_compare, tasks, wrap_eq,
};
use fixtures::lean::Ordering as LeanOrdering;
use fixtures::rt::{List, Nat};
use leanto_rs_tests::vectors;
use serde_json::Value;

fn vec_of<T: Clone>(xs: List<T>) -> Vec<T> {
    xs.iter().cloned().collect()
}

fn lean_cmp(v: &Value, i: usize, j: usize) -> &str {
    v["cmp"][i][j].as_str().unwrap()
}

fn ord_str(o: LeanOrdering) -> &'static str {
    match o {
        LeanOrdering::Lt => "lt",
        LeanOrdering::Eq => "eq",
        LeanOrdering::Gt => "gt",
    }
}

/// `==` as Lean's `==`, and `HashSet` keeps as many values as Lean's.
fn check_eq<T: Eq + Hash + Clone + Debug>(what: &str, xs: &[T], v: &Value) {
    for (i, a) in xs.iter().enumerate() {
        for (j, b) in xs.iter().enumerate() {
            assert_eq!(a == b, v["eq"][i][j].as_bool().unwrap(), "{what}: {a:?} == {b:?}");
        }
    }
    let set: HashSet<T> = xs.iter().cloned().collect();
    assert_eq!(set.len() as u64, v["distinct"].as_u64().unwrap(), "{what}: HashSet");
}

/// `lean_compare` as Lean's `compare`, and sorting with it (stable) puts the
/// same values as Lean's stable sort at each position. None of these types
/// has an `Ord`: Lean does not prove their `compare` agrees with `==`
/// (tests/rs/tests/lean_compare.rs).
fn check_ord<T: Clone + Debug>(
    what: &str,
    xs: &[T],
    v: &Value,
    lean_compare: impl Fn(&T, &T) -> Ordering,
    compare: impl Fn(&T, &T) -> &'static str,
) {
    for (i, a) in xs.iter().enumerate() {
        for (j, b) in xs.iter().enumerate() {
            let want = match lean_cmp(v, i, j) {
                "lt" => Ordering::Less,
                "gt" => Ordering::Greater,
                _ => Ordering::Equal,
            };
            assert_eq!(lean_compare(a, b), want, "{what}: {a:?} lean_compare {b:?}");
            assert_eq!(compare(a, b), lean_cmp(v, i, j), "{what}: generated compare");
        }
    }
    let mut sorted = xs.to_vec();
    sorted.sort_by(&lean_compare);
    let lean: Vec<&T> = v["sorted"].as_array().unwrap().iter().map(|i| &xs[i.as_u64().unwrap() as usize]).collect();
    for (r, l) in sorted.iter().zip(lean) {
        assert_eq!(format!("{r:?}"), format!("{l:?}"), "{what}: sorted {sorted:?}");
    }
}

#[test]
fn hand_written_beq_and_hashable() {
    let v = vectors("userinstances.json");
    let ks = vec_of(keys());
    check_eq("Key", &ks, &v["keys"]);
    for a in &ks {
        for b in &ks {
            assert_eq!(key_eq(&a.clone(), &b.clone()), a == b);
        }
    }
    // the colors of tests/vectors/UserInstances.lean
    let cs = [Color::Red, Color::Crimson, Color::Blue, Color::Red];
    check_eq("Color", &cs, &v["colors"]);
    assert!(color_eq(Color::Red, Color::Crimson) && Color::Red == Color::Crimson);
}

#[test]
fn hand_written_ord() {
    let v = vectors("userinstances.json");
    let rs = vec_of(revs());
    check_eq("Rev", &rs, &v["revs"]);
    check_ord("Rev", &rs, &v["revs"], Rev::lean_compare, |a, b| ord_str(rev_compare(&a.clone(), &b.clone())));
    let ts = vec_of(tasks());
    check_eq("Task", &ts, &v["tasks"]);
    check_ord("Task", &ts, &v["tasks"], Task::lean_compare, |a, b| ord_str(task_compare(&a.clone(), &b.clone())));
    let ss = vec_of(shapes());
    check_eq("Shape", &ss, &v["shapes"]);
    check_ord("Shape", &ss, &v["shapes"], Shape::lean_compare, |a, b| ord_str(shape_compare(a.clone(), b.clone())));
}

#[test]
fn derived_beq_over_a_hand_written_field() {
    let t = |k: &str, n: u64| Tagged { key: Key { name: k.into() }, n: Nat::from(n) };
    assert!(t("Ab", 1) == t("aB", 1) && tagged_eq(&t("Ab", 1), &t("aB", 1)));
    assert!(t("Ab", 1) != t("aB", 2) && !tagged_eq(&t("Ab", 1), &t("aB", 2)));
    let set: HashSet<Tagged> = [t("Ab", 1), t("aB", 1), t("AB", 1), t("ab", 2)].into_iter().collect();
    assert_eq!(set.len(), 2);
}

#[test]
fn hand_written_inhabited_is_default() {
    let v = vectors("userinstances.json");
    let d = Cfg::default();
    assert_eq!(d.retries, Nat::from(v["cfgDefault"]["retries"].as_u64().unwrap()));
    assert_eq!(d.name, v["cfgDefault"]["name"].as_str().unwrap());
    assert_eq!(cfg_at(&List::new(), &Nat::from(0)), d);
}

#[test]
fn generic_hand_written_beq_is_only_lean_s() {
    // `Wrap` has no `PartialEq` (its Lean `==` needs `α`'s instance): only
    // the generated function compares
    let w = |n: u64| Wrap { val: Nat::from(n) };
    assert!(wrap_eq(&w(1), &w(2)));
}
