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

/// Counts its clones: a copy of a list of these clones each one.
#[derive(Debug, PartialEq)]
struct Counted(std::rc::Rc<std::cell::Cell<usize>>);

impl Clone for Counted {
    fn clone(&self) -> Counted {
        self.0.set(self.0.get() + 1);
        Counted(self.0.clone())
    }
}

#[test]
fn modify_updates_an_unshared_element_in_place() {
    // `Array.modify xs i (·.push x)` on an array of arrays: the element is
    // taken out of the (unshared) outer array before `f` runs, so `f`
    // pushes onto it in place instead of copying its 100 elements
    let clones = std::rc::Rc::new(std::cell::Cell::new(0));
    let inner: List<Counted> = (0..100).map(|_| Counted(clones.clone())).collect();
    let outer = List::from(vec![List::new(), inner, List::new()]);
    clones.set(0);
    let i = Nat::from(1u64);
    let outer = outer.modify(&i, |xs| xs.push(Counted(clones.clone())));
    assert_eq!(clones.get(), 0);
    assert_eq!(outer[1].len(), 101);
    assert_eq!([outer[0].len(), outer[2].len()], [0, 0]);
    // the last element, and a shared outer array (its elements then shared)
    let kept = outer.clone();
    let outer = outer.modify(&Nat::from(2u64), |xs| xs.push(Counted(clones.clone())));
    assert_eq!([outer[1].len(), outer[2].len(), kept[2].len()], [101, 1, 0]);
    let outer = outer.modify(&i, |xs| xs.push(Counted(clones.clone())));
    assert_eq!(clones.get(), 101);
    assert_eq!([outer[1].len(), kept[1].len()], [102, 101]);
}
