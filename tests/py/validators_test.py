"""Luhn and IBAN validation (Examples/Validators.lean; port of
tests/ts/validators.test.ts), against tests/vectors/validators.json."""

import json
from pathlib import Path
from typing import Any

from gen import leanto_rt as rt
from gen.examples import validators as W

V: dict[str, Any] = json.loads((Path(__file__).parent / "../vectors/validators.json").read_text())


def fbits(bits: str) -> float:
    return rt.f64_from_bits(int(bits))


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


def test_fixed_width_fields() -> None:
    """Fixed-width integer fields (Examples/Validators.lean): fits-checks
    (narrow-then-widen round trips), signed decimal parses that reject on
    overflow, a Float-to-Int32 wire count, and the 8-bit frame's
    length/checksum bytes (against tests/vectors/validators.json)."""
    fits: list[dict[str, Any]] = V["fits"]
    assert len(fits) == 18
    for c in fits:
        actual = {"fitsI8": W.fits_i8(int(c["v"])), "fitsI16": W.fits_i16(int(c["v"])), "fitsI32": W.fits_i32(int(c["v"]))}
        assert actual == {k: c[k] for k in actual}, c["v"]
    parses: list[dict[str, Any]] = V["parses"]
    assert len(parses) == 25
    for c in parses:
        actual = {"i8": None if W.parse_i8(c["input"]) is None else str(W.parse_i8(c["input"])),
                  "i16": None if W.parse_i16(c["input"]) is None else str(W.parse_i16(c["input"])),
                  "i32": None if W.parse_i32(c["input"]) is None else str(W.parse_i32(c["input"])),
                  "i64": None if W.parse_int64(c["input"]) is None else str(W.parse_int64(c["input"]))}
        assert actual == {k: c[k] for k in actual}, c["input"]
    ftoi: list[dict[str, Any]] = V["floatToI32"]
    assert len(ftoi) == 11
    for c in ftoi:
        assert str(W.float_to_i32(fbits(c["bits"]))) == c["i32"], c["x"]
    bytes_: list[dict[str, Any]] = V["bytes"]
    assert len(bytes_) == 6
    for c in bytes_:
        actual = {"wireCount": str(W.wire_count(c["payload"])), "checksum": str(W.byte_checksum(c["payload"]))}
        assert actual == {k: c[k] for k in actual}, c["payload"]
    frames: list[dict[str, Any]] = V["frames"]
    assert len(frames) == 6
    for c in frames:
        assert W.frame_valid(int(c["count"]), int(c["checksum"]), c["payload"]) == c["valid"], c
