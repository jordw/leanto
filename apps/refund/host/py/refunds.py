"""The Python side of the refund workflow: a synchronous interpreter (a
worker process, say) around the generated code (gen/py/logic). It performs
the requests and writes the run's trace (`workflow_trace`), for `leanto
replay`; every rule is generated."""
from __future__ import annotations

from collections.abc import Callable
from typing import Protocol

from logic.refund import workflow as w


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


def refund(fx: Effects, request: w.RefundRequest, trace: Callable[[str], None] | None = None) -> w.Outcome:
    """Runs the workflow for `request`. `trace` receives the run's trace, also
    when an effect raises: the latest run is kept in a variable."""
    run = w.workflow_start(request)
    try:
        while isinstance(run.step, w.StepAwait):
            run = w.workflow_next(run, perform(fx, run.step.request))
        assert isinstance(run.step, w.StepDone)
        return run.step.result
    finally:
        if trace is not None:
            trace(w.workflow_trace(run))
