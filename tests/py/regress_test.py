"""Regressions found by the VERINA corpus (Fixtures/Regress.lean,
corpus/REPORT.md; port of tests/ts/regress.test.ts). Expected values are
Lean's own (`#eval`)."""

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
