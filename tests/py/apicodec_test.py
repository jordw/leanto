"""The API JSON codecs (docs/proposals/api-json.md, `--json api`) against Lean's
own vectors: every case of tests/vectors/apicodecs.json (from
tests/vectors/ApiCodecs.lean, written by `Leanto.EncodeApiJson` and
`Leanto.DecodeApiJson`) is replayed here, port of tests/ts/apicodec.test.ts.
  encode: the value the kind and args name encodes to the JSON text exactly,
    and that text decodes back to the value;
  decode: the JSON text is accepted, and the decoded value encodes to the Lean text;
  reject: the JSON text is rejected with Lean's error, word for word."""

import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

from apigen import leanto_rt as rt
from apigen.fixtures import api_json as A

VECTORS: list[dict[str, Any]] = json.loads((Path(__file__).parent / "../vectors/apicodecs.json").read_text())

CODECS: dict[str, rt.Codec[Any]] = {
    "bytes": A.bytes_api_codec,
    "counts": A.counts_api_codec,
    "dict": A.dict_api_codec,
    "labels": A.labels_api_codec,
    "event": A.event_api_codec,
    "mixed": A.mixed_api_codec,
    "stock": A.stock_api_codec,
}

# The values of tests/vectors/ApiCodecs.lean's sampleStock, sampleMixed and encCase kinds.
STOCK0 = A.Stock(
    sku="a-1",
    qty=7,
    total=250,
    wide=4294967295,
    big=2**70,
    tags=rt.map_of_list((("zeta", 1), ("alpha", 2), ("Éclair", 3))),
    by_id=rt.map_of_list(((10, 65535), (2, 0))),
    levels=rt.tree_map_of((("b", 255), ("a", 0))),
    note='x"y\n',
    lvl="high",
)
STOCK1 = A.Stock(
    sku="",
    qty=0,
    total=0,
    wide=0,
    big=0,
    tags=rt.map_of_list(()),
    by_id=rt.map_of_list(()),
    levels=rt.tree_map_of(()),
    note=None,
    lvl="low",
)
MIXED0 = A.Mixed(
    pair=(255, 9007199254740991),
    res=rt.Ok(65535),
    opt=3,
    units=rt.Some(None),
    list_=(0, 4294967295),
)
MIXED1 = A.Mixed(pair=(0, 0), res=rt.Err("bad"), opt=None, units=None, list_=())

BUILDERS: dict[str, Callable[[list[str]], object]] = {
    "stock": lambda a: STOCK0 if a[0] == "0" else STOCK1,
    "event": lambda a: (
        A.EventAdded(STOCK0) if a[0] == "added" else A.EventBumped(255) if a[0] == "bumped" else A.EventGone()
    ),
    "mixed": lambda a: MIXED0 if a[0] == "0" else MIXED1,
    "bytes": lambda a: (
        A.Bytes(255, 65535, 4294967295) if a[0] == "max" else A.Bytes(0, 0, 0)
    ),
    "counts": lambda a: (
        A.Counts(9007199254740991, -9007199254740991) if a[0] == "max" else A.Counts(0, 0)
    ),
    "dict": lambda a: A.Dict(
        rt.map_of_list(
            (("9", 1), ("10", 2), ("b", 3), ("007", 4), ("-1", 5), ("2147483648", 6))
            if a[0] == "keys"
            else (("b", 1), ("a", 255), ("é", 7))
        )
    ),
}


def test_api_codecs_agree_with_lean_on_every_vector() -> None:
    seen: set[str] = set()
    assert VECTORS, "no vectors"
    for v in VECTORS:
        op = v["op"]
        if op == "encode":
            kind: str = v["kind"]
            args: list[str] = v["args"]
            label = f"encode {kind} {' '.join(args)}"
            assert kind in BUILDERS, f"no Python builder for {kind}"
            seen.add(kind)
            codec = CODECS[kind]
            value = BUILDERS[kind](args)
            assert codec.encode(value) == v["json"], f"{label}: encode differs"
            assert codec.encode(codec.decode(v["json"])) == v["json"], (
                f"{label}: decode(Lean's JSON) does not encode back to it"
            )
        elif op == "decode":
            codec = CODECS[v["type"]]
            decoded = codec.decode(v["json"])
            assert codec.encode(decoded) == v["value"], f"decode {v['type']} {v['json']}"
        elif op == "reject":
            codec = CODECS[v["type"]]
            try:
                codec.decode(v["json"])
            except rt.DecodeError as e:
                assert str(e) == v["error"], f"reject {v['type']} {v['json']}: got {str(e)!r}"
            else:
                raise AssertionError(f"reject {v['type']} {v['json']}: accepted, expected {v['error']!r}")
        else:
            raise AssertionError(f"unknown op {op}")
    assert seen == set(BUILDERS), "a Python builder has no Lean vector"


def test_api_codecs_read_a_raw_lone_surrogate_in_a_map_key_as_u_fffd() -> None:
    # Lean's parser turns a lone surrogate into U+FFFD, escaped or raw.
    text = '{"m":{"' + "\ud800" + '":1}}'
    codec = CODECS["dict"]
    assert codec.encode(codec.decode(text)) == '{"m":{"�":1}}'
