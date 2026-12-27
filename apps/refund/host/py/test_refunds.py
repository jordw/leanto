"""The Python host with in-memory effects."""
from __future__ import annotations

import dataclasses

from logic.refund import workflow as w
from refunds import refund, settle


class World:
    def __init__(self, *script: w.ProviderResult) -> None:
        self.payments = {"pay_1": w.Payment(id="pay_1", customer="cus_1", amount_cents=5000, refunded_cents=1000)}
        self.script = list(script)
        self.keys: list[str] = []
        self.made: dict[str, str] = {}
        self.recorded: set[str] = set()
        self.slept: list[int] = []
        self.mail: list[str] = []

    def load_payment(self, payment_id: str) -> w.Payment | None:
        return self.payments.get(payment_id)

    def provider_refund(self, payment_id: str, amount_cents: int, idempotency_key: str) -> w.ProviderResult:
        self.keys.append(idempotency_key)
        if self.script:
            return self.script.pop(0)
        self.made[idempotency_key] = f"pr_{idempotency_key}"
        return w.ProviderResultAccepted(ref=self.made[idempotency_key])

    def find_refund(self, idempotency_key: str) -> w.Lookup:
        ref = self.made.get(idempotency_key)
        return w.LookupAbsent() if ref is None else w.LookupFound(ref=ref)

    def record_refund(self, refund_id: str, payment_id: str, amount_cents: int, provider_ref: str) -> None:
        if refund_id in self.recorded:
            return
        self.recorded.add(refund_id)
        p = self.payments[payment_id]
        self.payments[payment_id] = dataclasses.replace(p, refunded_cents=p.refunded_cents + amount_cents)

    def sleep(self, ms: int) -> None:
        self.slept.append(ms)

    def email(self, customer: str, message: str) -> None:
        self.mail.append(f"{customer}: {message}")


def request(rid: str, cents: int) -> w.RefundRequest:
    return w.RefundRequest(refund_id=rid, payment_id="pay_1", amount_cents=cents, reason="damaged")


def test_retried_then_refunded() -> None:
    world = World(w.ProviderResultUnavailable(), w.ProviderResultUnavailable())
    assert refund(world, request("re_1", 2500)) == w.OutcomeRefunded(provider_ref="pr_re_1")
    assert world.keys == ["re_1", "re_1", "re_1"]
    assert world.slept == [1000, 2000]
    assert world.payments["pay_1"].refunded_cents == 3500
    assert world.mail == ["cus_1: We refunded 2500 cents of payment pay_1."]


def test_not_known() -> None:
    world = World(w.ProviderResultUnavailable(), w.ProviderResultUnavailable(), w.ProviderResultUnavailable())
    assert refund(world, request("re_1", 2500)) == w.OutcomeUnsettled(reason="the provider was unavailable 3 times")
    assert world.payments["pay_1"].refunded_cents == 1000


def test_settled_later() -> None:
    lost = (w.ProviderResultUnavailable(),) * 3
    world = World(*lost)
    assert isinstance(refund(world, request("re_1", 2500)), w.OutcomeUnsettled)
    assert settle(world, request("re_1", 2500)) == w.OutcomeFailed(reason="the provider has no such refund")
    # the provider had made it, and only its answers were lost
    world = World(*lost)
    assert isinstance(refund(world, request("re_1", 2500)), w.OutcomeUnsettled)
    world.made["re_1"] = "pr_1"
    for _ in range(2):
        assert settle(world, request("re_1", 2500)) == w.OutcomeRefunded(provider_ref="pr_1")
        assert world.payments["pay_1"].refunded_cents == 3500


def test_no_such_payment() -> None:
    world = World()
    out = refund(world, dataclasses.replace(request("re_1", 10), payment_id="pay_404"))
    assert out == w.OutcomeRejected(reason="no payment pay_404")
