"""The Python side of the refund workflow: a synchronous interpreter (a
worker process, say) around the generated code (gen/py/logic). It performs
the requests; every rule is generated."""
from __future__ import annotations

from typing import Protocol

from logic.refund import workflow as w


class Effects(Protocol):
    def load_payment(self, payment_id: str) -> w.Payment | None: ...
    def provider_refund(self, payment_id: str, amount_cents: int, idempotency_key: str) -> w.ProviderResult: ...
    def find_refund(self, idempotency_key: str) -> w.Lookup: ...
    def record_refund(self, refund_id: str, payment_id: str, amount_cents: int, provider_ref: str) -> None:
        """Once per `refund_id`: again, it changes nothing."""
        ...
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
        case w.RequestFindRefund(idempotency_key=key):
            return w.ResponseLookup(result=fx.find_refund(key))
        case w.RequestNotify(customer=customer, message=message):
            fx.email(customer, message)
            return w.ResponseNotified()


def refund(fx: Effects, request: w.RefundRequest) -> w.Outcome:
    """Runs the workflow for `request` to its end. If that is `OutcomeUnsettled`,
    keep the request, hold other refunds of the payment, and `settle` it later."""
    return run(fx, w.start(request))


def settle(fx: Effects, request: w.RefundRequest) -> w.Outcome:
    """Settles a refund that was unsettled, once no call for it can still be
    under way. It may be unsettled again: try later."""
    return run(fx, w.reconcile(request))


def run(fx: Effects, step: w.Step[w.State, w.Request, w.Outcome]) -> w.Outcome:
    while isinstance(step, w.StepAwait):
        step = w.resume(step.state, perform(fx, step.request))
    return step.result
