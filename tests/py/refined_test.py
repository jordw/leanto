"""Decoders of refined types (Fixtures.Refined, audit finding H5; port of
tests/ts/refined.test.ts): every case of tests/vectors/refined.json (Lean's
verdicts, tests/vectors/Refined.lean) is decoded; a value Lean has must
decode, encode back to the same text and give Lean's result; JSON no Lean
value encodes to must raise DecodeError with the message Lean gives."""

import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

from gen import leanto_rt as rt
from gen.fixtures import refined as R

XS = (10, 20, 30, 40)

TYPES: dict[str, tuple[rt.Codec[Any], Callable[[Any], object] | None]] = {
    "Table": (R.table_codec, lambda t: str(R.at_cursor(t))),
    "Grid": (R.grid_codec, None),
    "Pos": (R.pos_codec, lambda p: R.pos_fact(p)),
    "Range": (R.range_codec, lambda r: str(R.range_width(r))),
    "Cursor": (R.cursor_codec, lambda c: str(R.cursor_at(XS, c))),
    "Evens": (R.evens_codec, None),
    "Shape": (R.shape_codec, lambda s: str(R.shape_area(s))),
    "Boxes": (R.boxes_codec, None),
}
"""Per type: its codec, and the function whose result Lean gives (as the vectors write it)."""


def test_decoders_accept_and_reject_as_lean_does() -> None:
    cases: list[dict[str, Any]] = json.loads(
        (Path(__file__).parent / "../vectors/refined.json").read_text(encoding="utf-8"))
    assert cases
    for c in cases:
        codec, f = TYPES[c["type"]]
        label = f"{c['type']} {c['json']}"
        if "error" in c:
            with pytest.raises(rt.DecodeError) as e:
                codec.decode(c["json"])
            assert str(e.value) == c["error"], label
        else:
            v = codec.decode(c["json"])
            assert codec.encode(v) == c["json"], label
            assert (None if f is None else f(v)) == c.get("result"), label
