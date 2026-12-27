"""The generated Python against Lean's own runs (vectors/consent.json, computed
by vectors/Vectors.lean): fed the same responses, the generated workflow takes
the same steps."""
from __future__ import annotations

import dataclasses
import json
import pathlib
import re
from typing import Any, cast

from logic.examples import consent as w

VECTORS: list[Any] = json.loads((pathlib.Path(__file__).parent.parent / "vectors" / "consent.json").read_text())
UNIONS = ("Step", "Request", "Phase", "Waiting", "Outcome", "Evidence")


def camel(s: str) -> str:
    return re.sub(r"_([a-z0-9])", lambda m: m[1].upper(), s.removesuffix("_"))


def to_json(v: Any) -> Any:
    """What Lean's JSON has for a value: a number as a string of digits, a
    record's fields, and a constructor's name as the "tag" beside its fields."""
    if isinstance(v, (bool, str)):
        return v
    if isinstance(v, int):
        return str(v)
    if isinstance(v, tuple):
        return [to_json(x) for x in cast("tuple[Any, ...]", v)]
    out = {camel(f.name): to_json(getattr(v, f.name)) for f in dataclasses.fields(v)}
    name = type(v).__name__
    for u in UNIONS:
        if name.startswith(u):
            tag = name.removeprefix(u)
            return {"tag": tag[0].lower() + tag[1:], **out}
    return out


def action(j: Any) -> w.ActionDesc:
    return w.ActionDesc(
        id=j["id"], kind=j["kind"], target=j["target"], params=j["params"], amount=int(j["amount"]), unit=j["unit"], digest=j["digest"]
    )


def request(j: Any) -> w.ConsentRequest:
    p = j["policy"]
    return w.ConsentRequest(
        action=action(j["action"]),
        agent_id=j["agentId"],
        requested_at=int(j["requestedAt"]),
        expires_at=int(j["expiresAt"]),
        policy=w.Policy(low_max=int(p["lowMax"]), medium_max=int(p["mediumMax"])),
    )


def evidence(j: Any) -> w.Evidence:
    match j["tag"]:
        case "userMessage":
            return w.EvidenceUserMessage(text=j["text"])
        case "reaction":
            return w.EvidenceReaction(request_id=j["requestId"], up=j["up"])
        case "signedLink":
            return w.EvidenceSignedLink(request_id=j["requestId"], digest=j["digest"], token=j["token"])
        case "signedLinkChecked":
            return w.EvidenceSignedLinkChecked(request_id=j["requestId"], digest=j["digest"], valid=j["valid"])
        case "modelClaim":
            return w.EvidenceModelClaim(text=j["text"])
        case _:
            raise AssertionError(j)


def response(j: Any) -> w.Response:
    match j["tag"]:
        case "evidenceReceived":
            return w.ResponseEvidenceReceived(ev=evidence(j["ev"]))
        case "executeRequested":
            return w.ResponseExecuteRequested(action=action(j["action"]), now=int(j["now"]))
        case "tick":
            return w.ResponseTick(now=int(j["now"]))
        case "linkVerdict":
            return w.ResponseLinkVerdict(valid=j["valid"])
        case "actionDone":
            return w.ResponseActionDone(ok=j["ok"])
        case "notified":
            return w.ResponseNotified()
        case _:
            raise AssertionError(j)


def test_vectors() -> None:
    assert len(VECTORS) >= 8
    for i, v in enumerate(VECTORS):
        assert v["steps"], f"vector {i}"
        step = w.start(request(v["input"]))
        for k, e in enumerate(v["steps"]):
            assert to_json(step) == e["step"], f"vector {i}, step {k}"
            if e["response"] is None:
                assert k == len(v["steps"]) - 1, f"vector {i}"
                break
            assert isinstance(step, w.StepAwait), f"vector {i}, step {k}"
            step = w.resume(step.state, response(e["response"]))
