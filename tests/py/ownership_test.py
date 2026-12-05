"""Host code may keep the values it passes to generated functions: those are
never updated in place (Leanto/Own.lean, "The boundary with host code";
port of tests/ts/ownership.test.ts). And what generated code returns holds
tuples only: Python's arrays updated in place are lists, made tuples where
host code gets them (Leanto/Own.lean, "Python")."""

import dataclasses
from typing import cast

from gen.fixtures import aliasing as A
from gen.leanto_rt import Owned


def inp() -> A.Hold:
    return A.Hold(log=(1,), tags=("t",), n=0)


def no_lists(v: object) -> bool:
    """Whether `v` holds no list, through tuples and dataclasses."""
    if isinstance(v, list):
        return False
    if isinstance(v, tuple):
        return all(no_lists(x) for x in cast(tuple[object, ...], v))
    if dataclasses.is_dataclass(v):
        return all(no_lists(getattr(v, f.name)) for f in dataclasses.fields(v))
    return True


def test_values_the_host_passes_are_not_updated_in_place() -> None:
    h = inp()
    a = A.hold_run(h, 3)
    b = A.hold_run(h, 3)
    assert h == inp()
    assert a == b
    c = A.hold_step(a, 9)
    assert a == b
    assert A.hold_step(a, 9) == c
    assert A.hold_step(h, 9) == A.hold_step(inp(), 9)
    assert h == inp()


def test_returned_values_hold_tuples() -> None:
    a = A.hold_run(inp(), 5)
    c = A.hold_step(a, 9)
    for v in (a, c, A.hold_run(a, 0), A.hold_step(inp(), 1)):
        assert no_lists(v)
        assert hash(v) == hash(dataclasses.replace(v))
    assert a == A.Hold(log=(1, 4, 3, 2, 1, 0), tags=("t", "4", "3", "2", "1", "0"), n=5)
    assert {a: 1}[A.hold_run(inp(), 5)] == 1
    assert A.hold_codec.decode(A.hold_codec.encode(a)) == a


def test_an_owned_list_cannot_be_compared() -> None:
    xs: Owned[int] = Owned([1, 2])
    for other in ((1, 2), [1, 2], xs):
        try:
            _ = xs == other
        except AssertionError:
            pass
        else:
            raise AssertionError("compared")
