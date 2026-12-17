"""The generated Python against Lean's own runs (vectors/refund.json): fed the
same responses, the generated workflow takes the same steps, and its generated
trace (`workflow_trace`) is the trace Lean writes, byte for byte.

The expected text is Lean's raw line, byte for byte (as the Go, Java and Rust
checks compare it): never a re-encoding of the parsed value, which would hide
a byte difference in key order, escape style or number form. Each field's raw
bytes are read from the line without parsing them; the input and response spans
are handed to the generated decoders as text."""
from __future__ import annotations

import pathlib
from typing import TypeVar

from logic.refund import workflow as w

TEXT = (pathlib.Path(__file__).parent.parent / "vectors" / "refund.json").read_text()
LINES = [l.removesuffix(",") for l in TEXT.split("\n") if l.startswith("{")]


def _skip_ws(s: str, i: int) -> int:
    while i < len(s) and s[i] in " \t\r\n":
        i += 1
    return i


def _string_end(s: str, i: int) -> int:
    j = i + 1
    while s[j] != '"':
        j += 2 if s[j] == "\\" else 1
    return j + 1


def _value_end(s: str, i: int) -> int:
    if s[i] == '"':
        return _string_end(s, i)
    if s[i] not in "{[":
        j = i
        while j < len(s) and s[j] not in ",}] \t\r\n":
            j += 1
        return j
    depth = 0
    j = i
    while j < len(s):
        c = s[j]
        if c == '"':
            j = _string_end(s, j)
        else:
            if c in "{[":
                depth += 1
            if c in "}]":
                depth -= 1
            j += 1
            if depth == 0:
                return j
    return j


def _members(s: str) -> list[tuple[str, str]]:
    """Members of a JSON object/array as (key, raw value) pairs (key "" in an array)."""
    obj = s[0] == "{"
    end = len(s) - 1
    out: list[tuple[str, str]] = []
    i = 1
    while True:
        i = _skip_ws(s, i)
        if i >= end:
            break
        key = ""
        if obj:
            ke = _string_end(s, i)
            key = s[i + 1 : ke - 1]
            i = _skip_ws(s, ke)
            assert s[i] == ":"
            i = _skip_ws(s, i + 1)
        ve = _value_end(s, i)
        out.append((key, s[i:ve]))
        i = _skip_ws(s, ve)
        if i < end and s[i] == ",":
            i += 1
    return out


def _field(s: str, key: str) -> str:
    for k, v in _members(s):
        if k == key:
            return v
    raise AssertionError(f"no field {key} in {s[:80]}")


def _elements(s: str) -> list[str]:
    return [v for _k, v in _members(s)]


T = TypeVar("T")


def _ok(r: w.Except[str, T]) -> T:
    assert isinstance(r, w.ExceptOk), r
    return r.a


def test_vectors() -> None:
    assert len(LINES) > 40
    for i, line in enumerate(LINES):
        assert line.endswith("}"), f"vector {i} is not one trace on one line"
        run = w.workflow_start(_ok(w.decode_refund_request(_field(line, "input"))))
        for e in _elements(_field(line, "steps")):
            raw = _field(e, "response")
            if raw == "null":
                break
            assert isinstance(run.step, w.StepAwait), f"vector {i}"
            run = w.workflow_next(run, _ok(w.decode_response(raw)))
        assert w.workflow_trace(run) == line, f"vector {i}"


# Was "resume before start is an error": a run can only come from
# workflow_start now. What is left to check is a run that is done.
def test_response_to_a_done_run() -> None:
    run = w.workflow_start(w.RefundRequest(refund_id="re_1", payment_id="pay_1", amount_cents=0, reason="x"))
    assert isinstance(run.step, w.StepDone)
    assert w.workflow_next(run, w.ResponseNotified()) == run
