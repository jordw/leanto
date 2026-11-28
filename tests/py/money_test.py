"""Money formatting and parsing (Examples/Money.lean; port of
tests/ts/money.test.ts), against tests/vectors/money.json."""

import json
from pathlib import Path
from typing import Any

from gen.examples import money as M

V: dict[str, Any] = json.loads((Path(__file__).parent / "../vectors/money.json").read_text())


def opt(x: int | None) -> str | None:
    return None if x is None else str(x)


def test_format_and_parse_reproduce_every_lean_amount() -> None:
    cases: list[dict[str, Any]] = V["format"]
    assert len(cases) == 346
    for c in cases:
        s = M.format_(int(c["cents"]))
        actual = {"format": s, "parse": opt(M.parse(s)), "parsePlain": opt(M.parse(c["plain"]))}
        assert actual == {k: c[k] for k in actual}, c["cents"]


def test_parse_accepts_and_rejects_as_lean_does() -> None:
    cases: list[dict[str, Any]] = V["parse"]
    assert len(cases) == 63
    for c in cases:
        assert opt(M.parse(c["input"])) == c["parse"], repr(c["input"])
