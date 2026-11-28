"""Luhn and IBAN validation (Examples/Validators.lean; port of
tests/ts/validators.test.ts), against tests/vectors/validators.json."""

import json
from pathlib import Path
from typing import Any

from gen.examples import validators as W

V: dict[str, Any] = json.loads((Path(__file__).parent / "../vectors/validators.json").read_text())


def test_luhn_reproduces_every_lean_verdict_and_check_digit() -> None:
    cases: list[dict[str, Any]] = V["luhn"]
    assert len(cases) == 110
    for c in cases:
        actual = {"valid": W.luhn_valid(c["input"]), "checkDigit": W.luhn_check_digit(c["input"])}
        assert actual == {k: c[k] for k in actual}, c["input"]


def test_iban_reproduces_every_lean_verdict_and_check_digits() -> None:
    cases: list[dict[str, Any]] = V["iban"]
    assert len(cases) == 81
    for c in cases:
        assert W.iban_valid(c["input"]) == c["valid"], c["input"]
    checks: list[dict[str, Any]] = V["ibanCheckDigits"]
    assert len(checks) == 50
    for c in checks:
        d = W.iban_check_digits(c["country"], c["bban"])
        actual = {"checkDigits": d, "valid": W.iban_valid(c["country"] + d + c["bban"])}
        assert actual == {k: c[k] for k in actual}, f"{c['country']} {c['bban']}"
