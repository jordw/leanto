"""Replays every suite of Fixtures.Replay (Fixtures/Replay/*.lean): each case
runs in the generated code and must give the string Lean gave
(tests/vectors/replay.json, from tests/vectors/Replay.lean)."""

import json
from pathlib import Path

import pytest

from gen.fixtures.replay import Suite
from gen.fixtures.replay.all import suites

ROWS: list[dict[str, str]] = json.loads((Path(__file__).parent / "../vectors/replay.json").read_text())
SUITES = suites()


def test_the_suites_are_leans() -> None:
    assert [s.name for s in SUITES] == list(dict.fromkeys(r["suite"] for r in ROWS))


@pytest.mark.parametrize("suite", SUITES, ids=lambda s: s.name)
def test_suite(suite: Suite) -> None:
    want = [r for r in ROWS if r["suite"] == suite.name]
    failures: list[str] = []
    for i, c in enumerate(suite.cases):
        try:
            got = c.run(None)
        except Exception as e:  # noqa: BLE001 (a case that raises is a failure, reported with the rest)
            got = f"raised {e!r}"
        w = want[i] if i < len(want) else None
        if w is None or w["case"] != c.name or w["result"] != got:
            failures.append(f"{c.name}: got {got}; Lean: {'no case' if w is None else w['case'] + ' = ' + w['result']}")
    assert failures == []
    assert len(suite.cases) == len(want)
