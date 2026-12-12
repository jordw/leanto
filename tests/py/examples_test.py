"""What host code sees of the generated Python for Examples/. Results of
Examples.Cart and Fixtures.Spike are Lean's, replayed in every language
(Fixtures/Replay/Cart.lean, Fixtures/Replay/Spike.lean)."""

import typing

from gen.examples import cart as B


def test_tier_is_a_literal_of_its_constructors() -> None:
    tiers: tuple[B.Tier, ...] = ("basic", "silver", "gold")
    assert typing.get_args(B.Tier.__value__) == tiers
