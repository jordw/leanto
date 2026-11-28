//! Type classes (Fixtures/Classes.lean; port of tests/ts/classes.test.ts):
//! dictionaries for user instances and generic functions, native code for
//! builtin instances.

use std::sync::Arc;

use fixtures::fixtures::classes::{
    Money, count_eq, count_money, count_nat, has_sku, larger, order, same_amount, total, totals,
};
use fixtures::init::data::ord::basic::Ordering;
use fixtures::init::prelude::BEq;
use fixtures::rt::{List, Nat};
use leanto_rs_tests::nats;

fn money(c: u64) -> Money {
    Money {
        cents: Nat::from(c),
    }
}

#[test]
fn derived_beq_on_a_structure() {
    assert!(same_amount(money(5), money(5)));
    assert!(!same_amount(money(5), money(6)));
}

#[test]
fn generic_function_with_a_beq_dictionary() {
    assert_eq!(
        count_money(money(1), List::from([money(1), money(2), money(1)])),
        Nat::from(2)
    );
    assert_eq!(count_nat(Nat::from(3), nats(&[3, 3, 4])), Nat::from(2));
    // callers from Rust pass the dictionary themselves
    let inst = BEq {
        beq: Arc::new(|a: String, b: String| a == b),
    };
    let xs = List::from(["x", "y", "x"].map(String::from));
    assert_eq!(count_eq(inst, "x".to_string(), xs), Nat::from(2));
}

#[test]
fn builtin_instances_map_to_native_code() {
    assert_eq!(total(nats(&[1, 2, 3])), Nat::from(6));
    assert_eq!(total(List::new()), Nat::from(0));
    assert_eq!(totals(nats(&[1, 2])), (Nat::from(6), nats(&[0, 2, 4])));
    let skus = List::from(["a", "b"].map(String::from));
    assert!(has_sku(skus.clone(), "b".to_string()));
    assert!(!has_sku(skus, "c".to_string()));
    assert_eq!(larger(Nat::from(3), Nat::from(7)), Nat::from(7));
    assert_eq!(
        [
            order(Nat::from(1), Nat::from(2)),
            order(Nat::from(2), Nat::from(2)),
            order(Nat::from(3), Nat::from(2))
        ],
        [Ordering::Lt, Ordering::Eq, Ordering::Gt]
    );
}
