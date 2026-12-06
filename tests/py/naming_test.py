"""Names in generated Python (audit/py F15): a field named like a builtin that
annotations use is `str_`, so `typing.get_type_hints` reads the annotations
(the class namespace would otherwise shadow `str`); helpers are not named
after compiler internals. Answers from Lean (tests/vectors/hostvalues.json)."""

import json
import typing
from pathlib import Path

from gen import lean as L
from gen.fixtures import host_values as H
from gen.fixtures import visibility as V

LEAN: dict[str, str] = {
    c["call"]: c["result"]
    for c in json.loads((Path(__file__).parent / "../vectors/hostvalues.json").read_text())
}


def test_a_field_named_like_a_builtin() -> None:
    n = H.Named(str_="ab", int_=3)
    assert H.named_len(n) == int(LEAN["namedLen ab 3"])
    assert typing.get_type_hints(H.Named) == {"str_": str, "int_": int}
    # the JSON keys are still Lean's field names
    assert H.named_codec.encode(n) == '{"str":"ab","int":"3"}'
    assert H.named_codec.decode('{"str":"ab","int":"3"}') == n


def test_no_compiler_internals_in_names() -> None:
    names = [n for m in (L, H, V) for n in vars(m) if not n.startswith("__")]
    assert not [n for n in names if n.startswith("_private_") or "_spec_" in n]
    # a private Lean function is named by its user name
    assert "_label" in vars(V)
