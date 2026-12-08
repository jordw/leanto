"""Money formatting and parsing (Examples/Money.lean; port of
tests/ts/money.test.ts), against tests/vectors/money.json."""

import json
from pathlib import Path
from typing import Any

from gen import leanto_rt as rt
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


def fbits(bits: str) -> float:
    """Reconstruct the exact double from its IEEE-754 bits (`Float.toString`
    is C `%f` and does not round-trip 5e-324/1e300)."""
    return rt.f64_from_bits(int(bits))


def test_float_int64_money_ops() -> None:
    """Float and Int64 money ops (Examples/Money.lean): round to a cent,
    convert at a Float rate, apply a percentage, truncating splits, and the
    wrapping ledger (against tests/vectors/money.json)."""
    rnd: list[dict[str, Any]] = V["round"]
    assert len(rnd) == 17
    for c in rnd:
        assert str(M.round_cents(fbits(c["bits"]))) == c["round"], c["x"]
    conv: list[dict[str, Any]] = V["convert"]
    assert len(conv) == 12
    for c in conv:
        assert str(M.convert_cents(int(c["amount"]), fbits(c["rateBits"]))) == c["convert"], c["rate"]
    pct: list[dict[str, Any]] = V["percent"]
    assert len(pct) == 10
    for c in pct:
        assert str(M.percent_of(int(c["amount"]), fbits(c["pctBits"]))) == c["percent"], c["pct"]
    split: list[dict[str, Any]] = V["split"]
    assert len(split) == 10
    for c in split:
        assert str(M.split_charge(int(c["amount"]), int(c["n"]))) == c["split"]
        assert str(M.charge_remainder(int(c["amount"]), int(c["n"]))) == c["remainder"]
    add: list[dict[str, Any]] = V["add"]
    assert len(add) == 6
    for c in add:
        assert str(M.cents_add(int(c["a"]), int(c["b"]))) == c["sum"], c["a"]
    ledger: list[dict[str, Any]] = V["ledger"]
    assert len(ledger) == 4
    for c in ledger:
        assert str(M.ledger_balance(tuple(int(x) for x in c["charges"]))) == c["balance"], c["charges"]
