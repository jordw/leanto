"""Semantic versioning (Examples/Semver.lean; port of tests/ts/semver.test.ts):
parsing, precedence and ranges are generated from Lean. Every case must match
Lean's own result (tests/vectors/semver.json, from tests/vectors/Semver.lean)."""

import json
from pathlib import Path
from typing import Any

from gen.examples import semver as S

V: dict[str, Any] = json.loads((Path(__file__).parent / "../vectors/semver.json").read_text())


def ident(i: S.Ident) -> dict[str, str]:
    return {"num": str(i.n)} if isinstance(i, S.IdentNum) else {"alnum": i.s}


def as_json(v: S.Version) -> dict[str, Any]:
    return {"major": str(v.major), "minor": str(v.minor), "patch": str(v.patch),
            "pre": [ident(i) for i in v.pre], "build": list(v.build), "printed": S.version_to_string(v)}


def parsed(s: str) -> S.Version:
    v = S.version_parse(s)
    assert v is not None, f"{s} parses"
    return v


def test_parse_and_print() -> None:
    assert len(V["parse"]) == 69
    for c in V["parse"]:
        v = S.version_parse(c["input"])
        assert (None if v is None else as_json(v)) == c["result"], repr(c["input"])


def test_precedence() -> None:
    assert len(V["compare"]) == 1024
    for c in V["compare"]:
        assert S.version_compare(parsed(c["a"]), parsed(c["b"])) == c["result"], f"{c['a']} vs {c['b']}"


def test_ranges() -> None:
    for c in V["ranges"]:
        assert (S.range_parse(c["range"]) is not None) == c["valid"], repr(c["range"])
    assert len(V["satisfies"]) == 999
    for c in V["satisfies"]:
        assert S.satisfies(c["range"], parsed(c["version"])) == c["result"], f"{c['version']} in {c['range']!r}"
