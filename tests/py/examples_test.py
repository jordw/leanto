"""What host code sees of the generated Python for Examples/ and
Fixtures/Spike.lean. Results are Lean's, replayed in every language
(Fixtures/Replay/Cart.lean, Fixtures/Replay/Spike.lean); this file checks
only what a replayed case cannot."""

import typing

from gen.examples import cart as B
from gen.fixtures import spike as S


def test_tier_is_a_literal_of_its_constructors() -> None:
    tiers: tuple[B.Tier, ...] = ("basic", "silver", "gold")
    assert typing.get_args(B.Tier.__value__) == tiers


def test_self_tail_recursion_over_a_host_built_list_runs_as_a_loop() -> None:
    # 10^6 elements: a loop that copied the tail each step would never finish,
    # and recursion would hit Python's depth limit
    xs = tuple(range(1_000_000))
    S.sum_acc(xs, 0)
    S.last_or(0, xs)
