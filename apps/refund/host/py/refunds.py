"""The Python side of the refund workflow: a synchronous interpreter (a
worker process, say) around the generated code (gen/py/logic). It performs
the requests and records the run's trace with the generated recorder, for
`leanto replay`; every rule is generated."""
from __future__ import annotations

from typing import Protocol

from logic.lean import Leanto_Step, Leanto_StepAwait, Leanto_StepDone
from logic.leanto_rt import WorkflowRecorder
from logic.refund import workflow as w

# A run of the refund workflow, as `workflow_recorder()` makes it.
Run = WorkflowRecorder[w.RefundRequest, w.State, w.Response, Leanto_Step[w.State, w.Request, w.Outcome]]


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


def refund(fx: Effects, request: w.RefundRequest, run: Run | None = None) -> w.Outcome:
    """Runs the workflow for `request`, recording the trace in `run` (a new
    recorder when none is given). The trace is `run.text()`."""
    run = run if run is not None else w.workflow_recorder()
    step = run.start(request)
    while True:
        match step:
            case Leanto_StepDone(result=result):
                return result
            case Leanto_StepAwait(state=state, request=q):
                step = run.resume(state, perform(fx, q))
