"""Behaviour of the generated Python for Examples/ (port of tests/ts/examples.test.ts,
same expected values: Lean's semantics)."""

import typing

from gen.examples import cart as B
from gen.fixtures import spike as S


def test_subtotal_sums_unit_price_times_quantity() -> None:
    items = (B.LineItem(sku="a", unit_cents=250, qty=2), B.LineItem(sku="b", unit_cents=99, qty=3))
    assert B.subtotal(items) == 797
    assert B.subtotal(()) == 0
    # arbitrary precision: values beyond 2^64
    assert B.subtotal((B.LineItem(sku="x", unit_cents=2**70, qty=3),)) == 3 * 2**70


def test_tier_pct_matches_each_enum_constructor() -> None:
    tiers: tuple[B.Tier, ...] = ("basic", "silver", "gold")
    assert [B.tier_pct(t) for t in tiers] == [0, 5, 15]
    assert typing.get_args(B.Tier.__value__) == tiers


def test_nat_subtraction_truncates_at_zero() -> None:
    assert S.pos_nat_pred(S.PosNat(val=1)) == 0
    # stdOps: s.length + (n - 3) + xs.length, a.push n
    assert S.std_ops("ab", 1, (7,), (1,)) == (3, (1, 1))


def test_string_length_counts_code_points() -> None:
    assert S.std_ops("👍é", 3, (), ()) == (2, (3,))


def test_tagged_unions() -> None:
    assert S.area(S.ShapeCircle(r=2)) == 12
    assert S.area(S.ShapeRect(w=3, h=4)) == 12
    assert S.area(S.ShapeEmpty()) == 0


def test_polymorphic_functions_and_structures() -> None:
    assert S.first_or((), "d") == "d"
    assert S.first_or(("x", "y"), "d") == "x"
    assert S.swap(S.Pair(fst=1, snd=2)) == S.Pair(fst=2, snd=1)
    assert S.safe_head(("only",)) == "only"


def test_self_tail_recursion_over_a_list_runs_as_a_loop_in_linear_time() -> None:
    # 10^6 elements: a loop that copied the tail each step would never finish,
    # and recursion would hit Python's depth limit
    xs = tuple(range(1_000_000))
    assert S.sum_acc(xs, 0) == 999_999 * 1_000_000 // 2
    assert S.drop_small((1, 2, 30, 4)) == (30, 4)
    assert S.drop_small((1, 2)) == ()


def test_a_lambda_capturing_a_parameter_sees_the_value_of_its_own_iteration() -> None:
    # adders [1, 2] 10 [] = [fun y => y + 2 + 11, fun y => y + 1 + 10]
    assert [f(0) for f in S.adders((1, 2), 10, ())] == [13, 11]


def test_join_points_and_user_calls() -> None:
    assert S.classify(11, "!") == "big!"
    assert S.classify(10, "!") == "small!"
    # z = x + 1 = 3; z*z + z*x + y*z + x*y*z = 9 + 6 + 15 + 30
    assert S.join_pt(True, 2, 5) == 60
    assert S.quad(3) == 12
