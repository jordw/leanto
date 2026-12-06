"""The generated Python against Lean's own runs (vectors/refund.json): fed
the same responses, the generated workflow takes the same steps, which
encode to the same JSON."""
from __future__ import annotations

import json
import pathlib
from typing import Any

from logic.lean import Leanto_StepAwait, leanto_step_codec
from logic.refund import workflow as w

STEP = leanto_step_codec(w.state_codec, w.request_codec, w.outcome_codec)
VECTORS: list[dict[str, Any]] = json.loads((pathlib.Path(__file__).parent.parent / "vectors" / "refund.json").read_text())


def test_vectors() -> None:
    assert len(VECTORS) > 40
    for i, v in enumerate(VECTORS):
        step = w.start(w.refund_request_codec.decode_value(v["input"]))
        for k, e in enumerate(v["steps"]):
            assert STEP.encode_value(step) == e["step"], f"vector {i}, step {k}"
            if e["response"] is None:
                break
            assert isinstance(step, Leanto_StepAwait)
            step = w.resume(step.state, w.response_codec.decode_value(e["response"]))
