"""The generated Python against Lean's own runs (vectors/refund.json): fed the
same responses, the generated workflow takes the same steps, and its generated
trace recorder writes the trace Lean writes, byte for byte."""
from __future__ import annotations

import json
import pathlib
from typing import Any, cast

import pytest

from logic.lean import Leanto_StepAwait
from logic.refund import workflow as w

VECTORS: list[dict[str, Any]] = json.loads((pathlib.Path(__file__).parent.parent / "vectors" / "refund.json").read_text())


def test_vectors() -> None:
    assert len(VECTORS) > 40
    for i, v in enumerate(VECTORS):
        run = w.workflow_recorder()
        step = run.start(w.refund_request_codec.decode_value(v["input"]))
        for e in v["steps"]:
            if e["response"] is None:
                break
            assert isinstance(step, Leanto_StepAwait), f"vector {i}"
            step = run.resume(step.state, w.response_codec.decode_value(e["response"]))
        assert run.text() == json.dumps(v, ensure_ascii=False, separators=(",", ":")), f"vector {i}"


def test_resume_before_start() -> None:
    with pytest.raises(RuntimeError, match="resume before start"):
        w.workflow_recorder().resume(cast(w.State, None), w.ResponseNotified())
