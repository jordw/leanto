"""Constructor class names (samples/Python F6): always `<Type><Ctor>`, so a
type's classes are named the same whatever else its module declares; a
match-lambda's parameter named after its type (F10); `!=` on derived
equality a plain comparison (F12); closures made per element of a
comprehension keep their element. Answers from Lean
(tests/vectors/ctornames.json, from tests/vectors/CtorNames.lean)."""

import inspect
import json
from pathlib import Path

from gen import leanto_rt as rt
from gen.fixtures import ctor_names as C
from gen.fixtures.ctor_names import alone as A

LEAN: dict[str, str] = {
    c["call"]: c["result"]
    for c in json.loads((Path(__file__).parent / "../vectors/ctornames.json").read_text())
}

ITEMS = (C.Item(id=1, name="a"), C.Item(id=2, name="b"), C.Item(id=1, name="c"), C.Item(id=3, name="a"))
ITEMS_CODEC = rt.list_codec(C.item_codec)


def test_constructor_classes_are_prefixed_with_their_type() -> None:
    assert C.Outcome.__value__ == C.OutcomeRequested | C.OutcomeRejected
    assert C.Phase.__value__ == C.PhaseRequested | C.PhaseConfirmed | C.PhaseRejected
    assert C.describe(C.OutcomeRequested(id=7)) == json.loads(LEAN["describe requested 7"])
    assert C.describe(C.OutcomeRejected(reason="full")) == json.loads(LEAN["describe rejected full"])
    assert C.phase_codec.encode(C.phase_of(C.OutcomeRequested(id=7))) == LEAN["phaseOf requested 7"]
    assert C.phase_codec.encode(C.phase_of(C.OutcomeRejected(reason="full"))) == LEAN["phaseOf rejected full"]


def test_names_do_not_depend_on_other_types() -> None:
    # `Outcome` alone in its module: the same class names
    assert A.Outcome.__value__ == A.OutcomeRequested | A.OutcomeRejected
    assert A.describe(A.OutcomeRejected(reason="full")) == json.loads(LEAN["describe rejected full"])
    public = {n for n in C.__all__ if n.startswith("Outcome")}
    assert public == {n for n in A.__all__ if n.startswith("Outcome")}


def test_a_name_taken_by_a_type_gets_an_underscore() -> None:
    assert C.ShapeCircle(radius=2).radius == 2
    assert C.Shape.__value__ == C.ShapeCircle_ | C.ShapeDot
    assert C.area(C.ShapeCircle_(r=2)) == int(json.loads(LEAN["area circle 2"]))
    assert C.area(C.ShapeDot()) == int(json.loads(LEAN["area dot"]))


def test_a_match_lambda_parameter_is_named_after_its_type() -> None:
    assert list(inspect.signature(C.describe).parameters) == ["outcome"]
    assert C.describe(outcome=C.OutcomeRequested(id=7)) == json.loads(LEAN["describe requested 7"])
    assert list(inspect.signature(C.area).parameters) == ["shape"]


def test_not_equal_compares_directly() -> None:
    assert ITEMS_CODEC.encode(C.others(ITEMS, 1)) == LEAN["others items 1"]
    assert ITEMS_CODEC.encode(C.others(ITEMS, 4)) == LEAN["others items 4"]
    assert ITEMS_CODEC.encode(C.without_name(ITEMS, "a")) == LEAN["withoutName items a"]
    # (the body is the internal twin's, `_<name>_internal`: the exported
    # function converts the lists host code passes, Leanto/Backend/Python.lean)
    for name in ("others", "without_name"):
        src = inspect.getsource(getattr(C, f"_{name}_internal"))
        assert "!=" in src and ".beq(" not in src, src


def test_closures_made_per_element_keep_their_element() -> None:
    # a comprehension would share one `n` among the closures: (13, 13, 13)
    assert C.add_all((1, 2, 3), 10) == tuple(int(v) for v in json.loads(LEAN["addAll 1 2 3 10"]))
