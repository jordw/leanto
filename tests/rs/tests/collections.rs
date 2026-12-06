//! Std.HashMap and Array library functions (Fixtures/Collections.lean; port
//! of tests/ts/collections.test.ts). Expected values are Lean's own (`#eval`).

use fixtures::fixtures::collections::{
    all_pos, any_big, bump, count_of, drop_at, edit, evens, get_or, last_of, lookup, lookup_or,
    of_pairs, slice, sort_by_key, sort_desc, sort_strict, sum_all, sum_range, tally,
};
use fixtures::rt::{List, Nat};
use leanto_rs_tests::nats;

fn n(x: u64) -> Nat {
    Nat::from(x)
}

fn strs(xs: &[&str]) -> List<String> {
    xs.iter().map(|s| s.to_string()).collect()
}

fn pairs(xs: &[(u64, u64)]) -> List<(Nat, Nat)> {
    xs.iter().map(|&(a, b)| (n(a), n(b))).collect()
}

fn keyed(xs: &[(u64, &str)]) -> List<(Nat, String)> {
    xs.iter().map(|&(a, b)| (n(a), b.to_string())).collect()
}

#[test]
fn hash_map_insert_get_d_get_on_a_native_map() {
    assert_eq!(
        count_of(strs(&["a", "b", "a", "c", "a"]), "a".to_string()),
        n(3)
    );
    assert_eq!(count_of(strs(&["a", "b"]), "z".to_string()), n(0));
    assert_eq!(
        lookup(&of_pairs(pairs(&[(1, 10), (2, 20), (1, 11)])), &n(1)),
        Some(n(11))
    );
    assert_eq!(lookup(&of_pairs(pairs(&[(1, 10)])), &n(3)), None);
    assert_eq!(lookup_or(&of_pairs(pairs(&[(1, 10)])), &n(1)), n(10));
    assert_eq!(lookup_or(&of_pairs(pairs(&[(1, 10)])), &n(2)), n(0));
    // keys compare by value
    assert_eq!(tally(strs(&["x"])).get_opt(&"x".to_string()), Some(n(1)));
    assert_eq!(
        of_pairs(pairs(&[(5, 1)])).get_opt(&"5".parse().unwrap()),
        Some(n(1))
    );
}

#[test]
fn hash_map_erase_insert_if_new_modify_alter_size_contains_is_empty() {
    let m = of_pairs(pairs(&[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5)]));
    assert_eq!(edit(m.clone()), (n(4), (false, n(107))));
    assert_eq!(edit(of_pairs(List::new())), (n(2), (false, n(90))));
    // updates never modify their argument
    assert_eq!(m.len(), 5);
    assert_eq!(m.get_opt(&n(1)), Some(n(1)));
}

#[test]
fn array_functions_with_start_stop_ranges() {
    assert_eq!(sum_range(nats(&[1, 2, 3, 4, 5]), &n(1), &n(3)), n(5));
    assert_eq!(sum_range(nats(&[1, 2, 3, 4, 5]), &n(2), &n(99)), n(12));
    assert_eq!(sum_range(nats(&[1, 2, 3]), &n(3), &n(1)), n(0));
    assert_eq!(sum_all(nats(&[1, 2, 3])), n(6));
    assert_eq!(
        [
            all_pos(&nats(&[0, 1, 2]), &n(1), &n(3)),
            all_pos(&nats(&[0, 1, 2]), &n(0), &n(3))
        ],
        [true, false]
    );
    assert_eq!(
        [
            any_big(&nats(&[10, 1, 2]), &n(1), &n(9)),
            any_big(&nats(&[1, 10]), &n(0), &n(1)),
            any_big(&nats(&[1, 10]), &n(0), &n(2))
        ],
        [false, false, true]
    );
    assert_eq!(evens(nats(&[1, 2, 3, 4, 6]), &n(1), &n(4)), nats(&[2, 4]));
    assert_eq!(slice(nats(&[1, 2, 3, 4]), &n(1), &n(3)), nats(&[2, 3]));
    assert_eq!(slice(nats(&[1, 2, 3]), &n(2), &n(1)), List::new());
    assert_eq!(slice(nats(&[1, 2, 3]), &n(1), &n(10)), nats(&[2, 3]));
}

#[test]
fn array_modify_erase_idx_bang_back_get_d() {
    assert_eq!(bump(nats(&[1, 2]), &n(1)), nats(&[1, 3]));
    assert_eq!(bump(nats(&[1, 2]), &n(5)), nats(&[1, 2]));
    assert_eq!(drop_at(nats(&[1, 2, 3]), &n(1)), nats(&[1, 3]));
    // out of range Lean panics and returns `default`
    assert_eq!(drop_at(nats(&[1, 2, 3]), &n(7)), List::new());
    assert_eq!(last_of(&nats(&[1, 2, 3])), Some(n(3)));
    assert_eq!(last_of(&List::new()), None);
    assert_eq!(
        [get_or(&nats(&[1]), &n(0)), get_or(&nats(&[1]), &n(4))],
        [n(1), n(99)]
    );
}

#[test]
fn list_merge_sort_stable_and_leans_algorithm_for_orders_that_are_not_total() {
    assert_eq!(
        sort_desc(nats(&[3, 1, 4, 1, 5, 9, 2, 6])),
        nats(&[9, 6, 5, 4, 3, 2, 1, 1])
    );
    assert_eq!(
        sort_by_key(keyed(&[(2, "a"), (1, "b"), (2, "c"), (1, "d")])),
        keyed(&[(1, "b"), (1, "d"), (2, "a"), (2, "c")])
    );
    assert_eq!(
        sort_strict(keyed(&[(2, "a"), (1, "b"), (2, "c"), (1, "d"), (2, "e")])),
        keyed(&[(1, "d"), (1, "b"), (2, "e"), (2, "c"), (2, "a")])
    );
}
