"""Fixtures/Cases.lean, replayed by name (port of tests/ts/cases.test.ts):
`run(which, arg)` must give Lean's result for every case in
tests/vectors/cases.json, except the recursions deeper than Python's
recursion limit, which raise `rt.RecursionTooDeepError` naming the entry
point `run` (docs/limitations.md, "Recursion depth"). TOO_DEEP lists the
cases that may: the recursions (other than self tail calls) 20,000 or more
levels deep, and, past Python's default limit of 1,000 frames, the linear
ones 1,000 deep and `trees.path(300)` (several frames a level: the path and
its rendering). Each of them gives Lean's result or that error; the
deepest, 1,000,001 levels of mutual recursion, always raises it. No other
case may raise it."""

import json
from pathlib import Path
from typing import Any

from gen import leanto_rt as rt
from gen.fixtures import cases as C

V: list[dict[str, Any]] = json.loads((Path(__file__).parent / "../vectors/cases.json").read_text())

TOO_DEEP: list[str] = [
    "trees.path(300)",
    "deep.sumList(1000)",
    "deep.doubleAll(1000)",
    "deep.maxList(1000)",
    "deep.alternate(1000)",
    "deep.evens(1000)",
    "deep.addDigits(1000)",
    "deep.triangle(1000)",
    "deep.isort(1000)",
    "deep.joinWith(1000)",
    "deep.sumList(20000)",
    "deep.doubleAll(20000)",
    "deep.maxList(20000)",
    "deep.alternate(20000)",
    "deep.evens(20000)",
    "deep.addDigits(20000)",
    "deep.triangle(20000)",
    "deep.isort(20000)",
    "deep.joinWith(20000)",
    "rec.left(100000)",
    "rec.right(100000)",
    "rec.zigzag(100000)",
    "rec.sumTo(100000)",
    "rec.leftSum(100000)",
    "rec.cmds(100000)",
    "rec.evenSum(100000)",
    "rec.evenOdd(1000000)",
    "rec.evenOdd(1000001)",
    "trees.even(50000)",
    "trees.chain(100000)",
]


def test_named_cases_reproduce_lean() -> None:
    deep: list[str] = []
    for c in V:
        key = f"{c['which']}({c['arg']})"
        try:
            got = C.run(c["which"], c["arg"])
        except rt.RecursionTooDeepError as e:
            assert e.fn == "run", key
            assert str(e).startswith("leanto: recursion too deep in run (stack limit of Python"), str(e)
            deep.append(key)
            continue
        assert got == c["result"], key
    assert [k for k in deep if k not in TOO_DEEP] == [], "raised RecursionTooDeepError"
    assert "rec.evenOdd(1000001)" in deep, "1,000,001 levels raise RecursionTooDeepError"
