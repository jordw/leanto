//! Regressions found by the VERINA corpus (Fixtures/Regress.lean,
//! corpus/REPORT.md; port of tests/ts/regress.test.ts). Expected values are
//! Lean's own (`#eval`).

use fixtures::fixtures::regress::{
    Labeled, Narrow, Pt, Wide, bump_a, case_params, cell, count_below, count_below2, differ,
    doubles, first_odd, foo_, foo_2, foo_both, is_odd, is_pow2, is_sublist, label_of, mk_item,
    narrow, neg_neg, neg_neg_lit, not_below, payload, row, same_list, same_nested, same_pts,
    set_cell, square_root, utf8_sum, utf8_size, widths, fold_u16, swatches, dec_keys, doubled_has,
    big_elem, pow_e, shl_e, shr_e, lit_pow, lit_shl, lit_shr, char_e, list_get_d, list_set, list_erase, list_take,
    list_drop, arr_get_d, arr_set, arr_take, arr_modify, u8_e, u16_e, u32_e, u64_e, sum7, cons_all, pair_all, succ_all,
    bang_list, bang_arr, erase_bang, set_bang, collide_all, live_tag,
    append_loop,
};
use fixtures::rt::{Int, List, Nat};
use leanto_rs_tests::nats;

fn ints(xs: &[i64]) -> List<Int> {
    xs.iter().map(|&x| Int::from(x)).collect()
}

fn pt(x: u64, y: i64) -> Pt {
    Pt {
        x: Nat::from(x),
        y: Int::from(y),
    }
}

fn grid(rows: &[&[u64]]) -> List<List<Nat>> {
    rows.iter().map(|r| nats(r)).collect()
}

#[test]
fn decidable_is_a_bool() {
    let odd: Vec<bool> = [3, -3, 4, 0]
        .iter()
        .map(|&v| is_odd(&Int::from(v)))
        .collect();
    assert_eq!(odd, [true, true, false, false]);
    assert_eq!(
        [
            not_below(&Nat::from(1u64), &Nat::from(2u64)),
            not_below(&Nat::from(2u64), &Nat::from(2u64)),
            not_below(&Nat::from(3u64), &Nat::from(2u64)),
        ],
        [false, true, true]
    );
    assert!(differ("a", "b"));
    assert!(!differ("a", "a"));
    let pow2: Vec<bool> = [16, 8, 6, 1, 0, -4]
        .iter()
        .map(|&v| is_pow2(Int::from(v)))
        .collect();
    assert_eq!(pow2, [true, true, false, true, false, false]);
    assert_eq!(first_odd(&ints(&[2, 4, -3, 5])), Some(Nat::from(2u64)));
    assert_eq!(first_odd(&ints(&[2, 4])), None);
    assert_eq!(first_odd(&List::new()), None);
}

#[test]
fn eq_on_lists() {
    assert!(same_list(ints(&[1, 2]), ints(&[1, 2])));
    assert!(!same_list(ints(&[1, 2]), ints(&[1, 3])));
    assert!(same_list(List::new(), List::new()));
    assert!(!same_list(ints(&[1]), List::new()));
    assert!(!same_list(ints(&[1, 2]), ints(&[1])));
    let pts = |xs: &[(u64, i64)]| -> List<Pt> { xs.iter().map(|&(x, y)| pt(x, y)).collect() };
    assert!(same_pts(pts(&[(1, -1), (2, 2)]), pts(&[(1, -1), (2, 2)])));
    assert!(!same_pts(pts(&[(1, -1)]), pts(&[(1, 1)])));
    assert!(!same_pts(List::new(), pts(&[(0, 0)])));
    assert!(same_nested(grid(&[&[1], &[2, 3]]), grid(&[&[1], &[2, 3]])));
    assert!(!same_nested(grid(&[&[1], &[2, 3]]), grid(&[&[1], &[2]])));
    assert!(same_nested(grid(&[&[]]), grid(&[&[]])));
    let main = ints(&[3, 1, 2, 4]);
    let sub: Vec<bool> = [&[1, 2][..], &[2, 3], &[3, 1], &[4], &[5]]
        .iter()
        .map(|s| is_sublist(ints(s), main.clone()))
        .collect();
    assert_eq!(sub, [true, false, true, true, false]);
    assert!(is_sublist(List::new(), List::new()));
    assert!(!is_sublist(ints(&[1, 2, 3]), ints(&[1, 2])));
}

#[test]
fn names_that_collide_in_snake_case() {
    // `CountBelow`/`countBelow`, `N`/`n`, `aB`/`a_b`: the exported function
    // and the parameter keep their names
    assert_eq!(
        count_below(ints(&[1, 2, 3, 4, 5]), &Int::from(3)),
        Nat::from(2u64)
    );
    assert_eq!(count_below(List::new(), &Int::from(10)), Nat::from(0u64));
    assert_eq!(
        count_below(ints(&[-1, 0, 1]), &Int::from(0)),
        Nat::from(1u64)
    );
    assert_eq!(
        count_below2(ints(&[1, 2, 3, 4, 5]), &Int::from(3)),
        Nat::from(2u64)
    );
    let roots: Vec<Nat> = [16u64, 26, 0, 1, 15, 99]
        .iter()
        .map(|&v| square_root(&Nat::from(v)))
        .collect();
    assert_eq!(
        roots,
        nats(&[4, 5, 0, 1, 3, 9]).into_iter().collect::<Vec<_>>()
    );
    assert_eq!(
        case_params(&Nat::from(1u64), &Nat::from(2u64)),
        Nat::from(12u64)
    );
}

#[test]
fn get_bang_on_arrays_of_arrays() {
    let g = || grid(&[&[1, 2], &[3, 4]]);
    let n = |v: u64| Nat::from(v);
    assert_eq!(set_cell(g(), &n(1), &n(0), n(9)), grid(&[&[1, 2], &[9, 4]]));
    assert_eq!(set_cell(g(), &n(5), &n(0), n(9)), g());
    assert_eq!(cell(&g(), &n(1), &n(1)), n(4));
    assert_eq!(cell(&g(), &n(2), &n(0)), n(0));
    assert_eq!(cell(&g(), &n(0), &n(7)), n(0));
    let rs = List::from([ints(&[1, -2]), ints(&[3])]);
    assert_eq!(row(&rs.clone(), &n(0)), ints(&[1, -2]));
    assert_eq!(row(&rs.clone(), &n(1)), ints(&[3]));
    assert_eq!(row(&rs, &n(2)), List::new());
}

/// Found by a code review; the values are checked by `#guard` in Fixtures/Regress.lean.
#[test]
fn review_findings() {
    let z = Int::from;
    assert_eq!(
        vec![neg_neg(&z(5)), neg_neg(&z(-2)), neg_neg_lit(&z(2))],
        vec![z(5), z(-2), z(6)]
    );
    assert_eq!(
        [0, 4, -1, -5].map(|v| payload(&z(v))).to_vec(),
        vec![Nat::from(1), Nat::from(5), Nat::from(0), Nat::from(8)]
    );
    let n = Nat::from;
    let wide = || Wide { a: n(1), b: n(2), c: n(3) };
    assert!(narrow(wide()) == Narrow { a: n(1), b: n(2) });
    assert!(bump_a(wide()) == Wide { a: n(2), b: n(2), c: n(3) });
    assert_eq!(
        vec![label_of(mk_item("x".to_string())), label_of(Labeled::Blank)],
        vec!["x1", "?"]
    );
    assert_eq!(
        vec![foo_(&n(3)), foo_2(&n(3)), foo_both(&n(3)), doubles(&n(1), &n(2))],
        vec![n(4), n(6), n(406), n(12)]
    );
}

#[test]
fn utf8_bytes_and_uint_width_conversions() {
    assert_eq!(
        vec![utf8_sum("aé€𝄞"), utf8_size("aé€𝄞"), utf8_size("")],
        vec![Nat::from(1676), Nat::from(10), Nat::from(0)]
    );
    assert_eq!(widths(0xFFFF_FF01), (1, 0x2_FFFF_FD03));
    assert_eq!(fold_u16([200u8, 255, 1].into_iter().collect()), 15427);
}

#[test]
fn review_2026_11_29() {
    // keys with a derived `BEq`; host-order lists as a haystack
    assert_eq!(
        [swatches(&nats(&[0, 1, 2, 3, 4, 5, 6, 7])), swatches(&nats(&[])), dec_keys(&nats(&[0, 1, 2, 3, 4, 5, 6]))],
        [Nat::from(6u64), Nat::from(0u64), Nat::from(6u64)]
    );
    assert_eq!(
        [
            doubled_has(&nats(&[1, 2, 3]), &Nat::from(4u64)),
            doubled_has(&nats(&[1, 2, 3]), &Nat::from(3u64)),
            big_elem(&nats(&[1, 5]), &Nat::from(5u64)),
            big_elem(&nats(&[1, 5]), &Nat::from(1u64))
        ],
        [true, false, true, false]
    );
}

#[test]
fn module_under_a_module_with_its_own_file() {
    assert_eq!(fixtures::fixtures::regress::child::via_parent(&Nat::from(3u64)), "p406");
}

#[test]
fn huge_nat_exponents_shifts_indices_and_code_points() {
    let n = |s: &str| -> Nat { s.parse().unwrap() };
    let big = n("18446744073709551616");
    assert_eq!(
        [pow_e(&n("1"), &big.clone()), pow_e(&n("0"), &big.clone()), pow_e(&n("2"), &n("10")), pow_e(&n("0"), &n("0"))],
        [n("1"), n("0"), n("1024"), n("1")]
    );
    assert_eq!(
        [
            shl_e(&n("0"), &big.clone()),
            shl_e(&n("3"), &n("4")),
            shr_e(&n("5"), &big.clone()),
            shr_e(&n("5"), &n("2147483648")),
            shr_e(&n("1180591620717411303424"), &n("64"))
        ],
        [n("0"), n("48"), n("0"), n("0"), n("64")]
    );
    assert_eq!(
        [lit_pow(&n("1")), lit_pow(&n("0")), lit_shl(&n("0")), lit_shr(&n("1099511627776"))],
        [n("1"), n("0"), n("0"), n("0")]
    );
    assert_eq!(
        [char_e(&n("4294967361")), char_e(&n("65")), char_e(&n("55296")), char_e(&n("1114111")), char_e(&n("18446744073709551681"))],
        [n("0"), n("65"), n("0"), n("1114111"), n("0")]
    );
    for i in [big.clone(), n("4294967297")] {
        assert_eq!(list_get_d(&nats(&[1, 2, 3]), &i.clone()), n("7"));
        assert_eq!(
            [
                list_set(nats(&[1, 2, 3]), i.clone()),
                list_erase(nats(&[1, 2, 3]), &i.clone()),
                list_take(nats(&[1, 2, 3]), &i.clone()),
                list_drop(nats(&[1, 2, 3]), &i.clone())
            ],
            [nats(&[1, 2, 3]), nats(&[1, 2, 3]), nats(&[1, 2, 3]), nats(&[])]
        );
        assert_eq!(arr_get_d(&nats(&[1, 2, 3]), &i.clone()), n("7"));
        assert_eq!(
            [arr_set(nats(&[1, 2, 3]), &i.clone()), arr_take(nats(&[1, 2, 3]), &i.clone()), arr_modify(nats(&[1, 2, 3]), &i.clone())],
            [nats(&[1, 2, 3]), nats(&[1, 2, 3]), nats(&[1, 2, 3])]
        );
    }
    assert_eq!(list_get_d(&nats(&[1, 2, 3]), &n("1")), n("2"));
    assert_eq!(
        [
            list_set(nats(&[1, 2, 3]), n("1")),
            list_erase(nats(&[1, 2, 3]), &n("1")),
            list_take(nats(&[1, 2, 3]), &n("1")),
            list_drop(nats(&[1, 2, 3]), &n("1")),
            arr_modify(nats(&[1, 2, 3]), &n("1"))
        ],
        [nats(&[1, 9, 3]), nats(&[1, 3]), nats(&[1]), nats(&[2, 3]), nats(&[1, 3, 3])]
    );
    let u = n("18446744078004584707");
    assert_eq!(
        [u64::from(u8_e(u.clone())), u64::from(u16_e(u.clone())), u64::from(u32_e(u.clone())), u64_e(u)],
        [3, 259, 65795, 4295033091]
    );
}

#[test]
fn function_of_seven_arguments() {
    assert_eq!(sum7(Nat::from(2u64)), Nat::from(49u64));
}

#[test]
fn builtin_constructors_as_functions() {
    assert_eq!(cons_all([nats(&[]), nats(&[1])].into_iter().collect()), [nats(&[0]), nats(&[0, 1])].into_iter().collect());
    assert_eq!(
        pair_all(nats(&[2, 3])),
        [(Nat::from(1u64), Nat::from(2u64)), (Nat::from(1u64), Nat::from(3u64))].into_iter().collect()
    );
    assert_eq!(succ_all(nats(&[0, 4])), nats(&[1, 5]));
}

#[test]
fn bang_accessors_out_of_range() {
    // (the messages go to stderr, which the other languages' tests check)
    let n = |k: u64| Nat::from(k);
    assert_eq!([bang_list(&nats(&[1, 2]), &n(5)), bang_arr(&nats(&[1, 2]), &n(5))], [n(0), n(0)]);
    assert_eq!([erase_bang(nats(&[1, 2]), &n(5)), set_bang(nats(&[1, 2]), &n(5))], [nats(&[]), nats(&[1, 2])]);
    assert_eq!([bang_list(&nats(&[1, 2]), &n(1)), bang_arr(&nats(&[1, 2]), &n(0))], [n(2), n(1)]);
    assert_eq!([erase_bang(nats(&[1, 2]), &n(0)), set_bang(nats(&[1, 2]), &n(1))], [nats(&[2]), nats(&[1, 9])]);
}

#[test]
fn types_and_constructors_whose_names_collide() {
    assert_eq!(collide_all(Nat::from(2u64)), Nat::from(36u64));
}

#[test]
fn and_inside_a_lambda_argument_append_in_a_do_block() {
    let ps = |xs: &[(&str, u64)]| -> List<(String, Nat)> { xs.iter().map(|&(s, k)| (s.to_string(), Nat::from(k))).collect() };
    assert_eq!(
        [live_tag(&ps(&[("a", 1), ("b", 2)]), ps(&[("a", 1)]), "a".to_string()), live_tag(&ps(&[("a", 1), ("a", 2)]), ps(&[("a", 1)]), "a".to_string())],
        [false, true]
    );
    assert_eq!(append_loop(&[nats(&[1]), nats(&[]), nats(&[2, 3])].into_iter().collect()), nats(&[1, 2, 3]));
}
