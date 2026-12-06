//! Library coverage (Fixtures/Lib.lean; port of tests/ts/lib.test.ts):
//! native mappings and library functions translated from their Lean
//! definitions.

use fixtures::fixtures::lib::{
    Order, add_one_to, all_paid, cents_of, doubled, first_id, label, last_cents, pair_sums, split,
    three, unpaid_total,
};
use fixtures::fixtures::spike::{last_or, pair_products};
use fixtures::rt::{List, Nat};
use leanto_rs_tests::nats;

fn order(id: &str, cents: u64, paid: bool) -> Order {
    Order {
        id: id.to_string(),
        cents: Nat::from(cents),
        paid,
    }
}

fn orders() -> List<Order> {
    List::from([
        order("a", 100, true),
        order("b", 250, false),
        order("c", 40, false),
    ])
}

#[test]
fn filter_fold_all_is_empty() {
    assert_eq!(unpaid_total(orders()), Nat::from(290));
    assert!(!all_paid(&orders()));
    assert!(!all_paid(&List::new()));
    assert!(all_paid(&List::from([orders()[0].clone()])));
}

#[test]
fn find_head_option_map_get_d() {
    assert_eq!(cents_of(&orders(), "b".to_string()), Nat::from(250));
    assert_eq!(cents_of(&orders(), "zz".to_string()), Nat::from(0));
    assert_eq!(first_id(&orders()), "a");
    assert_eq!(first_id(&List::new()), "none");
}

#[test]
fn get_last_option_bind_zip_with_partition_to_string() {
    assert_eq!(last_cents(&orders()), None);
    assert_eq!(
        last_cents(&List::from([orders()[0].clone()])),
        Some(Nat::from(100))
    );
    assert_eq!(last_cents(&List::new()), None);
    assert_eq!(
        pair_sums(nats(&[1, 2, 3]), nats(&[10, 20])),
        nats(&[11, 22])
    );
    let os = orders();
    assert_eq!(
        split(os.clone()),
        (
            List::from([os[0].clone()]),
            List::from([os[1].clone(), os[2].clone()])
        )
    );
    assert_eq!(label(&Nat::from(42)), "#42");
}

#[test]
fn cursor_offsets_a_tail_of_a_tail() {
    assert_eq!(
        pair_products(&nats(&[1, 2, 3, 4, 5]), Nat::from(0)),
        Nat::from(14)
    );
    assert_eq!(last_or(Nat::from(9), &List::new()), Nat::from(9));
    assert_eq!(last_or(Nat::from(9), &nats(&[1, 2, 3])), Nat::from(3));
    let big: List<Nat> = (0..1_000_000u64).map(Nat::from).collect();
    assert_eq!(last_or(Nat::from(0), &big), Nat::from(999_999));
}

#[test]
fn partial_application_and_functions_returning_functions() {
    assert_eq!(doubled(nats(&[1, 2])), nats(&[2, 4]));
    assert_eq!(add_one_to(nats(&[1, 2])), nats(&[2, 3]));
    assert_eq!(three(), Nat::from(3));
}
