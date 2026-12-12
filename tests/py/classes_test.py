"""Type classes (Fixtures/Classes.lean; port of tests/ts/classes.test.ts):
host code passes a dictionary of its own to a generic function. The
functions' results on Lean values are Lean's, replayed in every language
(Fixtures/Replay/Classes.lean)."""

from gen.fixtures import classes as C
from gen.lean import BEq


def test_host_code_passes_the_beq_dictionary_itself() -> None:
    eq: BEq[str] = BEq(beq=lambda a, b: a == b)
    assert C.count_eq(eq, "x", ("x", "y", "x")) == 2
