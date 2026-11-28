"""Regressions found by the VERINA corpus (Examples/Regress.lean,
corpus/REPORT.md; port of tests/ts/regress.test.ts). Expected values are
Lean's own (`#eval`)."""

from gen.examples import regress as R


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
