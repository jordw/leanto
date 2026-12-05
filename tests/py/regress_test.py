"""Regressions found by the VERINA corpus (Fixtures/Regress.lean,
corpus/REPORT.md; port of tests/ts/regress.test.ts). Expected values are
Lean's own (`#eval`)."""

import pytest

from gen.fixtures import regress as R
from gen.fixtures.regress import child


def pt(x: int, y: int) -> R.Pt:
    return R.Pt(x=x, y=y)


def test_decidable_is_a_bool() -> None:
    assert [R.is_odd(v) for v in (3, -3, 4, 0)] == [True, True, False, False]
    assert [R.not_below(1, 2), R.not_below(2, 2), R.not_below(3, 2)] == [False, True, True]
    assert [R.differ("a", "b"), R.differ("a", "a")] == [True, False]
    assert [R.is_pow2(v) for v in (16, 8, 6, 1, 0, -4)] == [True, True, False, True, False, False]
    assert [R.first_odd((2, 4, -3, 5)), R.first_odd((2, 4)), R.first_odd(())] == [2, None, None]


def test_eq_on_lists() -> None:
    assert [R.same_list((1, 2), (1, 2)), R.same_list((1, 2), (1, 3)), R.same_list((), ()),
            R.same_list((1,), ()), R.same_list((1, 2), (1,))] == [True, False, True, False, False]
    assert [R.same_pts((pt(1, -1), pt(2, 2)), (pt(1, -1), pt(2, 2))),
            R.same_pts((pt(1, -1),), (pt(1, 1),)), R.same_pts((), (pt(0, 0),))] == [True, False, False]
    assert [R.same_nested(((1,), (2, 3)), ((1,), (2, 3))), R.same_nested(((1,), (2, 3)), ((1,), (2,))),
            R.same_nested(((),), ((),))] == [True, False, True]
    main = (3, 1, 2, 4)
    assert [R.is_sublist((1, 2), main), R.is_sublist((2, 3), main), R.is_sublist((3, 1), main),
            R.is_sublist((4,), main), R.is_sublist((5,), main), R.is_sublist((), ()),
            R.is_sublist((1, 2, 3), (1, 2))] == [True, False, True, True, False, True, False]


def test_names_that_collide_in_snake_case() -> None:
    # `CountBelow`/`countBelow`, `N`/`n`, `aB`/`a_b`: the exported function
    # and the parameter keep their names
    assert [R.count_below((1, 2, 3, 4, 5), 3), R.count_below((), 10), R.count_below((-1, 0, 1), 0)] == [2, 0, 1]
    assert R.count_below2((1, 2, 3, 4, 5), 3) == 2
    assert [R.square_root(v) for v in (16, 26, 0, 1, 15, 99)] == [4, 5, 0, 1, 3, 9]
    assert R.case_params(1, 2) == 12


def test_get_bang_on_arrays_of_arrays() -> None:
    assert R.set_cell(((1, 2), (3, 4)), 1, 0, 9) == ((1, 2), (9, 4))
    assert R.set_cell(((1, 2), (3, 4)), 5, 0, 9) == ((1, 2), (3, 4))
    assert [R.cell(((1, 2), (3, 4)), 1, 1), R.cell(((1, 2), (3, 4)), 2, 0), R.cell(((1, 2), (3, 4)), 0, 7)] == [4, 0, 0]
    assert [R.row(((1, -2), (3,)), i) for i in (0, 1, 2)] == [(1, -2), (3,), ()]


def test_review_findings() -> None:
    """Found by a code review; the values are checked by `#guard` in Fixtures/Regress.lean."""
    assert [R.neg_neg(5), R.neg_neg(-2), R.neg_neg_lit(2)] == [5, -2, 6]
    assert [R.payload(v) for v in (0, 4, -1, -5)] == [1, 5, 0, 8]
    assert R.narrow(R.Wide(a=1, b=2, c=3)) == R.Narrow(a=1, b=2)
    assert R.bump_a(R.Wide(a=1, b=2, c=3)) == R.Wide(a=2, b=2, c=3)
    assert [R.label_of(R.mk_item("x")), R.label_of(R.Blank())] == ["x1", "?"]
    assert [R.foo_(3), R.foo_2(3), R.foo_both(3), R.doubles(1, 2)] == [4, 6, 406, 12]


def test_utf8_bytes_and_uint_width_conversions() -> None:
    assert [R.utf8_sum("aé€𝄞"), R.utf8_size("aé€𝄞"), R.utf8_size("")] == [1676, 10, 0]
    assert R.widths(0xFFFF_FF01) == (1, 0x2_FFFF_FD03)
    assert R.fold_u16((200, 255, 1)) == 15427


def test_review_2026_11_29() -> None:
    """Keys with a derived `BEq`; host-order lists as a haystack."""
    assert [R.swatches((0, 1, 2, 3, 4, 5, 6, 7)), R.swatches(()), R.dec_keys((0, 1, 2, 3, 4, 5, 6))] == [6, 0, 6]
    assert [R.doubled_has((1, 2, 3), 4), R.doubled_has((1, 2, 3), 3), R.big_elem((1, 5), 5),
            R.big_elem((1, 5), 1)] == [True, False, True, False]


def test_module_under_a_module_with_its_own_file() -> None:
    assert child.via_parent(3) == "p406"
    assert child.both_labels(3) == "child3/p3"  # the parent imported under an alias (audit/py F3)


def test_huge_nat_exponents_shifts_indices_and_code_points() -> None:
    big = 2**64
    assert [R.pow_e(1, big), R.pow_e(0, big), R.pow_e(2, 10), R.pow_e(0, 0)] == [1, 0, 1024, 1]
    assert [R.shl_e(0, big), R.shl_e(3, 4), R.shr_e(5, big), R.shr_e(5, 2**31), R.shr_e(2**70, 64)] == [0, 48, 0, 0, 64]
    assert [R.lit_pow(1), R.lit_pow(0), R.lit_shl(0), R.lit_shr(2**40)] == [1, 0, 0, 0]
    assert [R.char_e(2**32 + 65), R.char_e(65), R.char_e(0xD800), R.char_e(0x10FFFF), R.char_e(big + 0x41)] == \
        [0, 65, 0, 0x10FFFF, 0]
    for i in (big, 2**32 + 1):
        assert [R.list_get_d((1, 2, 3), i), R.list_set((1, 2, 3), i), R.list_erase((1, 2, 3), i), R.list_take((1, 2, 3), i),
                R.list_drop((1, 2, 3), i)] == [7, (1, 2, 3), (1, 2, 3), (1, 2, 3), ()]
        assert [R.arr_get_d((1, 2, 3), i), R.arr_set((1, 2, 3), i), R.arr_take((1, 2, 3), i), R.arr_modify((1, 2, 3), i)] == \
            [7, (1, 2, 3), (1, 2, 3), (1, 2, 3)]
    assert [R.list_get_d((1, 2, 3), 1), R.list_set((1, 2, 3), 1), R.list_erase((1, 2, 3), 1), R.list_take((1, 2, 3), 1),
            R.list_drop((1, 2, 3), 1), R.arr_modify((1, 2, 3), 1)] == [2, (1, 9, 3), (1, 3), (1,), (2, 3), (1, 3, 3)]
    u = 18446744078004584707
    assert [R.u8_e(u), R.u16_e(u), R.u32_e(u), R.u64_e(u)] == [3, 259, 65795, 4295033091]


def test_function_of_seven_arguments() -> None:
    assert R.sum7(2) == 49


def test_builtin_constructors_as_functions() -> None:
    assert [R.cons_all(((), (1,))), R.pair_all((2, 3)), R.succ_all((0, 4))] == [((0,), (0, 1)), ((1, 2), (1, 3)), (1, 5)]


def test_bang_accessors_print_leans_panic_message(capsys: pytest.CaptureFixture[str]) -> None:
    assert [R.bang_list((1, 2), 5), R.bang_arr((1, 2), 5), R.erase_bang((1, 2), 5), R.set_bang((1, 2), 5)] == \
        [0, 0, (), (1, 2)]
    assert capsys.readouterr().err.splitlines() == ["PANIC at List.get!Internal Init.GetElem:333:18: invalid index", "Error: index out of bounds", "PANIC at Array.eraseIdx! Init.Data.Array.Basic:1874:47: invalid index", "Error: index out of bounds"]
    assert [R.bang_list((1, 2), 1), R.bang_arr((1, 2), 0), R.erase_bang((1, 2), 0), R.set_bang((1, 2), 1)] == \
        [2, 1, (2,), (1, 9)]
    assert capsys.readouterr().err == ""


def test_types_and_constructors_whose_names_collide() -> None:
    assert R.collide_all(2) == 36


def test_and_inside_a_lambda_argument_append_in_a_do_block() -> None:
    assert [R.live_tag((("a", 1), ("b", 2)), (("a", 1),), "a"), R.live_tag((("a", 1), ("a", 2)), (("a", 1),), "a")] == \
        [False, True]
    assert R.append_loop(((1,), (), (2, 3))) == (1, 2, 3)
