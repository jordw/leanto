"""Host code may keep the values it passes to generated functions: those are
never updated in place (Leanto/Own.lean, "The boundary with host code";
port of tests/ts/ownership.test.ts). Python's arrays are tuples, which
cannot change; the test is here for parity."""

from gen.fixtures import aliasing as A


def inp() -> A.Hold:
    return A.Hold(log=(1,), tags=("t",), n=0)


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
