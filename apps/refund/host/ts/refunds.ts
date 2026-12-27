// The TypeScript side of the refund workflow: an interpreter that performs
// the requests the generated code (gen/ts) makes. Every rule (what can be
// refunded, retries, backoff, what to tell the customer) is generated; this
// file only talks to the database, the payment provider, the clock and email.
import type { Lookup, Outcome, Payment, ProviderResult, RefundRequest, Request, Response } from "../../gen/ts/Refund/Workflow.ts";
import { reconcile, resume, start } from "../../gen/ts/Refund/Workflow.ts";

/** The effects a host provides. */
export interface Effects {
  /** Database read. */
  loadPayment(id: string): Promise<Payment | null>;
  /** Database write, in one transaction: the refund row and the payment's
  `refundedCents`. Once per `refundId`: again, it changes nothing. */
  recordRefund(r: { refundId: string; paymentId: string; amountCents: bigint; providerRef: string }): Promise<void>;
  /** The payment provider. */
  provider: { refund(paymentId: string, amountCents: bigint, idempotencyKey: string): Promise<ProviderResult>; find(idempotencyKey: string): Promise<Lookup> };
  sleep(ms: number): Promise<void>;
  email(customer: string, message: string): Promise<void>;
}

/** 4xx that aren't a refusal: a timeout, a call with the same key under way, too early, too many. */
const tryAgain = [408, 409, 425, 429];

/** The payment provider over HTTP. `POST <base>/refunds`: 2xx is accepted, 4xx
declined but for `tryAgain`, anything else (5xx, no connection, a timeout)
unavailable. `GET <base>/refunds?key=...`: the refunds with that key, a list. */
export function httpProvider(base: string, timeoutMs = 10_000): Effects["provider"] {
  return {
    async refund(paymentId, amountCents, idempotencyKey) {
      let res: globalThis.Response;
      try {
        res = await fetch(`${base}/refunds`, {
          method: "POST",
          headers: { "content-type": "application/json", "idempotency-key": idempotencyKey },
          body: JSON.stringify({ payment: paymentId, amount: amountCents.toString() }),
          signal: AbortSignal.timeout(timeoutMs),
        });
      } catch {
        return { tag: "unavailable" };
      }
      const body = (await res.json().catch(() => ({}))) as { id?: unknown; error?: unknown };
      if (res.ok && typeof body.id === "string") return { tag: "accepted", ref: body.id };
      if (res.status >= 400 && res.status < 500 && !tryAgain.includes(res.status)) return { tag: "declined", reason: String(body.error ?? res.status) };
      return { tag: "unavailable" };
    },
    async find(idempotencyKey) {
      try {
        const res = await fetch(`${base}/refunds?key=${encodeURIComponent(idempotencyKey)}`, { signal: AbortSignal.timeout(timeoutMs) });
        const found: unknown = await res.json();
        // (only a list says that there is none: an error, 404 too, doesn't)
        if (!res.ok || !Array.isArray(found)) return { tag: "unavailable" };
        if (found.length === 0) return { tag: "absent" };
        const { id } = found[0] as { id?: unknown };
        return typeof id === "string" ? { tag: "found", ref: id } : { tag: "unavailable" };
      } catch {
        return { tag: "unavailable" };
      }
    },
  };
}

async function perform(fx: Effects, q: Request): Promise<Response> {
  switch (q.tag) {
    case "loadPayment":
      return { tag: "payment", payment: await fx.loadPayment(q.paymentId) };
    case "providerRefund":
      return { tag: "provider", result: await fx.provider.refund(q.paymentId, q.amountCents, q.idempotencyKey) };
    case "sleep":
      await fx.sleep(Number(q.ms));
      return { tag: "timerFired" };
    case "recordRefund":
      await fx.recordRefund(q);
      return { tag: "recorded" };
    case "findRefund":
      return { tag: "lookup", result: await fx.provider.find(q.idempotencyKey) };
    case "notify":
      await fx.email(q.customer, q.message);
      return { tag: "notified" };
  }
}

/** Run a refund to its end. If that is `unsettled`, keep the request, hold other
refunds of the payment, and `settle` it later. */
export const refund = (fx: Effects, request: RefundRequest): Promise<Outcome> => run(fx, start(request));

/** Settle a refund that was `unsettled`, once no call for it can still be under
way (an hour later, say). It may be `unsettled` again: try later. */
export const settle = (fx: Effects, request: RefundRequest): Promise<Outcome> => run(fx, reconcile(request));

async function run(fx: Effects, step: ReturnType<typeof start>): Promise<Outcome> {
  while (step.tag === "await") step = resume(step.state, await perform(fx, step.request));
  return step.result;
}
