//! Fixtures/UserInstances.lean (audit/rs R8): the generated types' `==`,
//! `Ord` (`<`, `sort`, `BTreeSet`), `Hash` (`HashSet`) and `Default` follow
//! the Lean type's own instances. Expected values are Lean's
//! (tests/vectors/userinstances.json, from tests/vectors/UserInstances.lean).

use std::cmp::Ordering;
use std::collections::{BTreeSet, HashSet};
use std::fmt::Debug;
use std::hash::Hash;

use fixtures::fixtures::user_instances::{
    Cfg, Color, Key, Tagged, Wrap, cfg_at, color_eq, key_eq, keys, rev_compare, revs, shape_compare, shapes,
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

/// `cmp` as Lean's `compare` where that is not `.eq`; on a Lean tie, `Equal`
/// exactly when `==` (Rust's `Ord` must agree with `==`). `sort` puts the
/// same values as Lean's stable sort at each position, up to Lean's ties.
fn check_ord<T: Ord + Clone + Debug>(what: &str, xs: &[T], v: &Value, compare: impl Fn(&T, &T) -> &'static str) {
    for (i, a) in xs.iter().enumerate() {
        for (j, b) in xs.iter().enumerate() {
            let want = match lean_cmp(v, i, j) {
                "lt" => Ordering::Less,
                "gt" => Ordering::Greater,
                _ if a == b => Ordering::Equal,
                _ => {
                    assert_ne!(a.cmp(b), Ordering::Equal, "{what}: {a:?} cmp {b:?}");
                    continue;
                }
            };
            assert_eq!(a.cmp(b), want, "{what}: {a:?} cmp {b:?}");
            assert_eq!(a < b, lean_cmp(v, i, j) == "lt", "{what}: {a:?} < {b:?}");
            assert_eq!(compare(a, b), lean_cmp(v, i, j), "{what}: generated compare");
        }
    }
    let mut sorted = xs.to_vec();
    sorted.sort();
    let lean: Vec<&T> = v["sorted"].as_array().unwrap().iter().map(|i| &xs[i.as_u64().unwrap() as usize]).collect();
    for (r, l) in sorted.iter().zip(lean) {
        assert_eq!(compare(r, l), "eq", "{what}: sorted {sorted:?}");
    }
    // a `BTreeSet` keeps the values `==` tells apart
    let set: BTreeSet<T> = xs.iter().cloned().collect();
    let distinct = xs.iter().enumerate().filter(|(i, a)| !xs[..*i].contains(a)).count();
    assert_eq!(set.len(), distinct, "{what}: BTreeSet");
}

#[test]
fn hand_written_beq_and_hashable() {
    let v = vectors("userinstances.json");
    let ks = vec_of(keys());
    check_eq("Key", &ks, &v["keys"]);
    for a in &ks {
        for b in &ks {
            assert_eq!(key_eq(a.clone(), b.clone()), a == b);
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
    check_ord("Rev", &rs, &v["revs"], |a, b| ord_str(rev_compare(a.clone(), b.clone())));
    let ts = vec_of(tasks());
    check_eq("Task", &ts, &v["tasks"]);
    check_ord("Task", &ts, &v["tasks"], |a, b| ord_str(task_compare(a.clone(), b.clone())));
    let ss = vec_of(shapes());
    check_eq("Shape", &ss, &v["shapes"]);
    check_ord("Shape", &ss, &v["shapes"], |a, b| ord_str(shape_compare(a.clone(), b.clone())));
}

#[test]
fn derived_beq_over_a_hand_written_field() {
    let t = |k: &str, n: u64| Tagged { key: Key { name: k.into() }, n: Nat::from(n) };
    assert!(t("Ab", 1) == t("aB", 1) && tagged_eq(t("Ab", 1), t("aB", 1)));
    assert!(t("Ab", 1) != t("aB", 2) && !tagged_eq(t("Ab", 1), t("aB", 2)));
    let set: HashSet<Tagged> = [t("Ab", 1), t("aB", 1), t("AB", 1), t("ab", 2)].into_iter().collect();
    assert_eq!(set.len(), 2);
}

#[test]
fn hand_written_inhabited_is_default() {
    let v = vectors("userinstances.json");
    let d = Cfg::default();
    assert_eq!(d.retries, Nat::from(v["cfgDefault"]["retries"].as_u64().unwrap()));
    assert_eq!(d.name, v["cfgDefault"]["name"].as_str().unwrap());
    assert_eq!(cfg_at(List::new(), Nat::from(0)), d);
}

#[test]
fn generic_hand_written_beq_is_only_lean_s() {
    // `Wrap` has no `PartialEq` (its Lean `==` needs `α`'s instance): only
    // the generated function compares
    let w = |n: u64| Wrap { val: Nat::from(n) };
    assert!(wrap_eq(w(1), w(2)));
}
