"""The generated Python against Lean's own runs (vectors/refund.json, computed
by vectors/Vectors.lean): fed the same responses, the generated workflow takes
the same steps."""
from __future__ import annotations

import dataclasses
import json
import pathlib
import re
from typing import Any

from logic.refund import workflow as w

VECTORS: list[Any] = json.loads((pathlib.Path(__file__).parent.parent / "vectors" / "refund.json").read_text())
UNIONS = ("Step", "Request", "Waiting", "Outcome")


def camel(s: str) -> str:
    return re.sub(r"_([a-z0-9])", lambda m: m[1].upper(), s.removesuffix("_"))


def to_json(v: Any) -> Any:
    """What Lean's JSON has for a value: a number as a string of digits, a
    record's fields, and a constructor's name as the "tag" beside its fields."""
    if isinstance(v, int):
        return str(v)
    if isinstance(v, str):
        return v
    out = {camel(f.name): to_json(getattr(v, f.name)) for f in dataclasses.fields(v)}
    name = type(v).__name__
    for u in UNIONS:
        if name.startswith(u):
            tag = name.removeprefix(u)
            return {"tag": tag[0].lower() + tag[1:], **out}
    return out


def payment(j: Any) -> w.Payment | None:
    if j is None:
        return None
    return w.Payment(id=j["id"], customer=j["customer"], amount_cents=int(j["amountCents"]), refunded_cents=int(j["refundedCents"]))


def result(j: Any) -> w.ProviderResult:
    match j["tag"]:
        case "accepted":
            return w.ProviderResultAccepted(ref=j["ref"])
        case "declined":
            return w.ProviderResultDeclined(reason=j["reason"])
        case "unavailable":
            return w.ProviderResultUnavailable()
        case _:
            raise AssertionError(j)


def lookup(j: Any) -> w.Lookup:
    match j["tag"]:
        case "found":
            return w.LookupFound(ref=j["ref"])
        case "absent":
            return w.LookupAbsent()
        case "unavailable":
            return w.LookupUnavailable()
        case _:
            raise AssertionError(j)


def response(j: Any) -> w.Response:
    match j["tag"]:
        case "payment":
            return w.ResponsePayment(payment=payment(j["payment"]))
        case "provider":
            return w.ResponseProvider(result=result(j["result"]))
        case "timerFired":
            return w.ResponseTimerFired()
        case "recorded":
            return w.ResponseRecorded()
        case "lookup":
            return w.ResponseLookup(result=lookup(j["result"]))
        case "notified":
            return w.ResponseNotified()
        case _:
            raise AssertionError(j)


def test_vectors() -> None:
    assert len(VECTORS) > 40
    assert {v["workflow"] for v in VECTORS} == {"Refund.workflow", "Refund.reconciliation"}
    for i, v in enumerate(VECTORS):
        q = v["input"]
        begin = {"Refund.workflow": w.start, "Refund.reconciliation": w.reconcile}[v["workflow"]]
        step = begin(
            w.RefundRequest(refund_id=q["refundId"], payment_id=q["paymentId"], amount_cents=int(q["amountCents"]), reason=q["reason"])
        )
        for k, e in enumerate(v["steps"]):
            assert to_json(step) == e["step"], f"vector {i}, step {k}"
            if e["response"] is None:
                assert k == len(v["steps"]) - 1, f"vector {i}"
                break
            assert isinstance(step, w.StepAwait), f"vector {i}, step {k}"
            step = w.resume(step.state, response(e["response"]))
