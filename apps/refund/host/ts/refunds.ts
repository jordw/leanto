// The TypeScript side of the refund workflow: an interpreter that performs
// the requests the generated code (gen/ts) makes. Every rule (what can be
// refunded, retries, backoff, what to tell the customer) is generated; this
// file only talks to the database, the payment provider, the clock and email.
import type { Outcome, Payment, ProviderResult, RefundRequest, Request, Response } from "../../gen/ts/Refund/Workflow.ts";
import { workflowNext, workflowStart, workflowTrace } from "../../gen/ts/Refund/Workflow.ts";

/** The effects a host provides. */
export interface Effects {
  /** Database read. */
  loadPayment(id: string): Promise<Payment | null>;
  /** Database write, in one transaction: the refund row and the payment's
  `refundedCents`. */
  recordRefund(r: { refundId: string; paymentId: string; amountCents: bigint; providerRef: string }): Promise<void>;
  /** The payment provider. */
  provider: { refund(paymentId: string, amountCents: bigint, idempotencyKey: string): Promise<ProviderResult> };
  sleep(ms: number): Promise<void>;
  email(customer: string, message: string): Promise<void>;
}

/** The payment provider over HTTP: `POST <base>/refunds`. 2xx is accepted,
4xx declined, anything else (5xx, no connection, a timeout) unavailable. */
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
      if (res.status >= 400 && res.status < 500) return { tag: "declined", reason: String(body.error ?? res.status) };
      return { tag: "unavailable" };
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
    case "notify":
      await fx.email(q.customer, q.message);
      return { tag: "notified" };
  }
}

/** Run a refund to its end. `trace` receives the run's trace (for `leanto
replay`), also when an effect throws: the latest run is kept in a variable. */
export async function refund(fx: Effects, request: RefundRequest, trace?: (json: string) => void): Promise<Outcome> {
  let run = workflowStart(request);
  try {
    while (run.step.tag === "await") run = workflowNext(run, await perform(fx, run.step.request));
    return run.step.result;
  } finally {
    trace?.(workflowTrace(run));
  }
}
