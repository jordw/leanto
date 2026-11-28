//! Behaviour of the generated Rust for Examples/ (port of
//! tests/ts/examples.test.ts, same expected values).

use examples::examples::billing::{LineItem, Tier, subtotal, tier_pct};
use examples::examples::spike::{
    Pair, PosNat, Shape, adders, area, classify, drop_small, first_or, join_pt, pos_nat_pred, quad,
    safe_head, std_ops, sum_acc, swap,
};
use examples::rt::{List, Nat};
use leanto_rs_tests::{nat, nats};

fn item(sku: &str, unit_cents: Nat, qty: u64) -> LineItem {
    LineItem {
        sku: sku.to_string(),
        unit_cents,
        qty: Nat::from(qty),
    }
}

#[test]
fn subtotal_sums_unit_price_times_quantity() {
    let items = List::from([item("a", Nat::from(250), 2), item("b", Nat::from(99), 3)]);
    assert_eq!(subtotal(items), Nat::from(797));
    assert_eq!(subtotal(List::new()), Nat::from(0));
    // no overflow: values beyond 2^64
    let big = nat("1152921504606846976"); // 2^60
    assert_eq!(subtotal(List::from([item("x", big.clone(), 3)])), big * 3);
    let huge = nat("18446744073709551616"); // 2^64
    assert_eq!(
        subtotal(List::from([item("x", huge, 3)])),
        nat("55340232221128654848")
    );
}

#[test]
fn tier_pct_matches_each_enum_constructor() {
    let pcts: Vec<Nat> = [Tier::Basic, Tier::Silver, Tier::Gold]
        .into_iter()
        .map(tier_pct)
        .collect();
    assert_eq!(pcts, vec![Nat::from(0), Nat::from(5), Nat::from(15)]);
}

#[test]
fn nat_subtraction_truncates_at_zero() {
    assert_eq!(pos_nat_pred(PosNat { val: Nat::from(1) }), Nat::from(0));
    // stdOps: s.length + (n - 3) + xs.length, a.push n
    assert_eq!(
        std_ops("ab".to_string(), Nat::from(1), nats(&[7]), nats(&[1])),
        (Nat::from(3), nats(&[1, 1]))
    );
}

#[test]
fn string_length_counts_code_points() {
    assert_eq!(
        std_ops("👍é".to_string(), Nat::from(3), List::new(), List::new()),
        (Nat::from(2), nats(&[3]))
    );
}

#[test]
fn tagged_unions() {
    assert_eq!(area(Shape::Circle { r: Nat::from(2) }), Nat::from(12));
    assert_eq!(
        area(Shape::Rect {
            w: Nat::from(3),
            h: Nat::from(4)
        }),
        Nat::from(12)
    );
    assert_eq!(area(Shape::Empty), Nat::from(0));
}

#[test]
fn polymorphic_functions_and_structures() {
    assert_eq!(first_or(List::<String>::new(), "d".to_string()), "d");
    assert_eq!(
        first_or(
            List::from(["x".to_string(), "y".to_string()]),
            "d".to_string()
        ),
        "x"
    );
    assert_eq!(
        swap(Pair {
            fst: Nat::from(1),
            snd: Nat::from(2)
        }),
        Pair {
            fst: Nat::from(2),
            snd: Nat::from(1)
        }
    );
    assert_eq!(safe_head(List::from(["only".to_string()])), "only");
}

#[test]
fn self_tail_recursion_over_a_list_runs_as_a_loop_in_linear_time() {
    // 10^6 elements: a loop that copied the tail each step would never finish
    let xs: List<Nat> = (0..1_000_000u64).map(Nat::from).collect();
    assert_eq!(
        sum_acc(xs, Nat::from(0)),
        Nat::from(999_999 * 1_000_000 / 2)
    );
    assert_eq!(drop_small(nats(&[1, 2, 30, 4])), nats(&[30, 4]));
    assert_eq!(drop_small(nats(&[1, 2])), List::new());
}

#[test]
fn a_lambda_capturing_a_parameter_sees_the_value_of_its_own_iteration() {
    // adders [1, 2] 10 [] = [fun y => y + 2 + 11, fun y => y + 1 + 10]
    let fs = adders(nats(&[1, 2]), Nat::from(10), List::new());
    let vs: Vec<Nat> = fs.iter().map(|f| f(Nat::from(0))).collect();
    assert_eq!(vs, vec![Nat::from(13), Nat::from(11)]);
}

#[test]
fn join_points_and_user_calls() {
    assert_eq!(classify(Nat::from(11), "!".to_string()), "big!");
    assert_eq!(classify(Nat::from(10), "!".to_string()), "small!");
    // z = x + 1 = 3; z*z + z*x + y*z + x*y*z = 9 + 6 + 15 + 30
    assert_eq!(join_pt(true, Nat::from(2), Nat::from(5)), Nat::from(60));
    assert_eq!(quad(Nat::from(3)), Nat::from(12));
}
