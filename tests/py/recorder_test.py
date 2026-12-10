"""Fixtures.Recorder (Fixtures/Recorder.lean): the generated trace recorders
against Lean's own traces (tests/vectors/recorder.json, from
tests/vectors/Recorder.lean): fed Lean's input and responses, each recorder
must write Lean's raw line, byte for byte -- escapes (quote, backslash,
newline, tab, U+0001, non-BMP), Int/Float values, and the boxed Option/Unit
responses included. The expected text is the raw line Lean wrote, never a
re-encoding of the parsed value."""

import json
import pathlib

from gen import leanto_rt as rt
from gen.fixtures import recorder as rec
from gen.lean import Leanto_StepAwait

TEXT = (pathlib.Path(__file__).parent.parent / "vectors" / "recorder.json").read_text(
    encoding="utf-8"
)
TRACES = [l.removesuffix(",") for l in TEXT.split("\n") if l.startswith("{")]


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
    raise AssertionError(f"no field {key} in {s}")


def _elements(s: str) -> list[str]:
    return [v for _k, v in _members(s)]


def _unboxed(raw: str) -> str:
    """The response inside Lean's boxing (`{"some": ...}` for a nullable response)."""
    return _field(raw, "some") if raw.startswith("{") else raw


def test_recorder_traces_are_leans_byte_for_byte() -> None:
    assert len(TRACES) == 6
    opt = rt.option_codec(rt.string_codec)
    for i, line in enumerate(TRACES):
        workflow = json.loads(_field(line, "workflow"))
        steps = _elements(_field(line, "steps"))
        if workflow == "Fixtures.Recorder.echoWorkflow":
            run = rec.echo_workflow_recorder()
            step = run.start(
                rec.echo_input_codec.decode_value(json.loads(_field(line, "input")))
            )
            for e in steps:
                raw = _field(e, "response")
                if raw == "null":
                    break
                assert isinstance(step, Leanto_StepAwait), f"trace {i}"
                step = run.resume(
                    step.state, opt.decode_value(json.loads(_unboxed(raw)))
                )
            assert run.text() == line, f"trace {i}"
        else:
            assert workflow == "Fixtures.Recorder.tickWorkflow", f"trace {i}"
            run = rec.tick_workflow_recorder()
            step = run.start(
                rec.tick_input_codec.decode_value(json.loads(_field(line, "input")))
            )
            for e in steps:
                raw = _field(e, "response")
                if raw == "null":
                    break
                assert isinstance(step, Leanto_StepAwait), f"trace {i}"
                step = run.resume(
                    step.state, rt.unit_codec.decode_value(json.loads(_unboxed(raw)))
                )
            assert run.text() == line, f"trace {i}"
