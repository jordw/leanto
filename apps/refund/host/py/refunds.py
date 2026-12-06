"""The Python side of the refund workflow: a synchronous interpreter (a
worker process, say) around the generated code (gen/py/logic). It performs
the requests and records the run's trace for `leanto replay`; every rule is
generated."""
from __future__ import annotations

import json
from typing import Protocol

from logic.lean import Leanto_StepAwait, Leanto_StepDone, Leanto_Step, leanto_step_codec
from logic.refund import workflow as w

STEP_CODEC = leanto_step_codec(w.state_codec, w.request_codec, w.outcome_codec)


class Effects(Protocol):
    def load_payment(self, payment_id: str) -> w.Payment | None: ...
    def provider_refund(self, payment_id: str, amount_cents: int, idempotency_key: str) -> w.ProviderResult: ...
    def record_refund(self, refund_id: str, payment_id: str, amount_cents: int, provider_ref: str) -> None: ...
    def sleep(self, ms: int) -> None: ...
    def email(self, customer: str, message: str) -> None: ...


def perform(fx: Effects, q: w.Request) -> w.Response:
    match q:
        case w.RequestLoadPayment(payment_id=pid):
            return w.ResponsePayment(payment=fx.load_payment(pid))
        case w.RequestProviderRefund(payment_id=pid, amount_cents=cents, idempotency_key=key):
            return w.ResponseProvider(result=fx.provider_refund(pid, cents, key))
        case w.RequestSleep(ms=ms):
            fx.sleep(ms)
            return w.ResponseTimerFired()
        case w.RequestRecordRefund(refund_id=rid, payment_id=pid, amount_cents=cents, provider_ref=ref):
            fx.record_refund(rid, pid, cents, ref)
            return w.ResponseRecorded()
        case w.RequestNotify(customer=customer, message=message):
            fx.email(customer, message)
            return w.ResponseNotified()


class Trace:
    """A run's trace, in the format `leanto replay` reads."""

    def __init__(self, request: w.RefundRequest) -> None:
        self.input = w.refund_request_codec.encode_value(request)
        self.steps: list[dict[str, object]] = []

    def step(self, s: Leanto_Step[w.State, w.Request, w.Outcome]) -> None:
        self.steps.append({"step": STEP_CODEC.encode_value(s), "response": None})

    def response(self, r: w.Response) -> None:
        self.steps[-1]["response"] = w.response_codec.encode_value(r)

    def text(self) -> str:
        return json.dumps({"workflow": "Refund.workflow", "input": self.input, "steps": self.steps},
                          separators=(",", ":"), ensure_ascii=False)


def refund(fx: Effects, request: w.RefundRequest, trace: Trace | None = None) -> w.Outcome:
    trace = trace or Trace(request)
    step = w.start(request)
    while True:
        trace.step(step)
        match step:
            case Leanto_StepDone(result=result):
                return result
            case Leanto_StepAwait(state=state, request=q):
                r = perform(fx, q)
                trace.response(r)
                step = w.resume(state, r)
