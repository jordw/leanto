"""Fixtures/PyOnly.lean: shapes only the Python backend is tested on so far
(audit/py, 2026-12-05). Expected values are the module's `#guard`s."""

from pyonly.fixtures import py_only as P


def test_type_parameter_named_like_a_class() -> None:
    # audit/py F4: `{α}` and `structure A` both printed as `A`
    assert P.pair_with_a("s", 3) == ("s", P.A(x=3))
    assert P.box_tag(P.box_a("abc")) == 10
