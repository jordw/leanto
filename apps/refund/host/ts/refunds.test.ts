// The TypeScript host end to end: an in-memory database, a fake clock and
// mailbox, and a payment provider over real HTTP (a node:http server on a
// free port) that fails the first two calls with 503 and keeps idempotency
// keys, as real providers do. With REFUND_TRACES set (run.sh), the runs'
// traces are written there for `leanto replay`.
import { test } from "node:test";
import assert from "node:assert/strict";
import { createServer, type Server } from "node:http";
import { mkdirSync, writeFileSync } from "node:fs";
import type { AddressInfo } from "node:net";
import * as rt from "../../gen/ts/runtime.ts";
import { resume, start, type Payment, type Response, type State, type Request, type Outcome } from "../../gen/ts/Refund/Workflow.ts";
import { RefundRequestCodec, ResponseCodec, StateCodec, RequestCodec, OutcomeCodec } from "../../gen/ts/Refund/Workflow.codec.ts";
import { Leanto_StepCodec } from "../../gen/ts/Lean.codec.ts";
import { httpProvider, refund, type Effects } from "./refunds.ts";

function save(name: string, trace: string): void {
  const dir = process.env["REFUND_TRACES"];
  if (dir === undefined) return;
  mkdirSync(dir, { recursive: true });
  writeFileSync(`${dir}/${name}.json`, trace);
}

/** A provider that answers 503 `failFirst` times, then refunds, once per
idempotency key. */
async function provider(failFirst: number): Promise<{ server: Server; base: string; calls: string[]; refunds: Map<string, string> }> {
  const calls: string[] = [];
  const refunds = new Map<string, string>();
  const server = createServer((req, res) => {
    let body = "";
    req.on("data", (c: Buffer) => (body += c.toString()));
    req.on("end", () => {
      const key = String(req.headers["idempotency-key"]);
      calls.push(key);
      const { amount } = JSON.parse(body) as { amount: string };
      res.setHeader("content-type", "application/json");
      if (calls.length <= failFirst) {
        res.statusCode = 503;
        res.end(JSON.stringify({ error: "try later" }));
      } else if (BigInt(amount) > 100_000n) {
        res.statusCode = 402;
        res.end(JSON.stringify({ error: "over the limit" }));
      } else {
        if (!refunds.has(key)) refunds.set(key, `pr_${refunds.size + 1}`);
        res.end(JSON.stringify({ id: refunds.get(key) }));
      }
    });
  });
  await new Promise<void>((ok) => server.listen(0, "127.0.0.1", ok));
  return { server, base: `http://127.0.0.1:${(server.address() as AddressInfo).port}`, calls, refunds };
}

function world(p: Effects["provider"]) {
  const payments = new Map<string, Payment>([
    ["pay_1", { id: "pay_1", customer: "cus_1", amountCents: 5000n, refundedCents: 1000n }],
  ]);
  const slept: number[] = [];
  const mail: string[] = [];
  const fx: Effects = {
    loadPayment: async (id) => payments.get(id) ?? null,
    recordRefund: async (r) => {
      const p = payments.get(r.paymentId);
      if (p === undefined) throw new Error(`no payment ${r.paymentId}`);
      payments.set(p.id, { ...p, refundedCents: p.refundedCents + r.amountCents });
    },
    provider: p,
    sleep: async (ms) => void slept.push(ms),
    email: async (customer, message) => void mail.push(`${customer}: ${message}`),
  };
  return { fx, payments, slept, mail };
}

const request = (refundId: string, amountCents: bigint) => ({ refundId, paymentId: "pay_1", amountCents, reason: "damaged" });

test("refunded after two 503s, over HTTP, with one idempotency key", async () => {
  const p = await provider(2);
  try {
    const w = world(httpProvider(p.base));
    const out = await refund(w.fx, request("re_1", 2500n), (t) => save("retried", t));
    assert.deepEqual(out, { tag: "refunded", providerRef: "pr_1" });
    assert.deepEqual(p.calls, ["re_1", "re_1", "re_1"]);
    assert.deepEqual(w.slept, [1000, 2000]);
    assert.equal(w.payments.get("pay_1")?.refundedCents, 3500n);
    assert.deepEqual(w.mail, ["cus_1: We refunded 2500 cents of payment pay_1."]);
  } finally {
    p.server.close();
  }
});

test("a second refund cannot take more than what is left", async () => {
  const p = await provider(0);
  try {
    const w = world(httpProvider(p.base));
    assert.deepEqual(await refund(w.fx, request("re_1", 3000n)), { tag: "refunded", providerRef: "pr_1" });
    const out = await refund(w.fx, request("re_2", 1500n), (t) => save("too-much", t));
    assert.deepEqual(out, { tag: "rejected", reason: "at most 1000 cents of payment pay_1 can be refunded" });
    assert.deepEqual(p.calls, ["re_1"]);
  } finally {
    p.server.close();
  }
});

test("the provider down: given up after three calls, nothing recorded", async () => {
  // nothing listens on this port: every call fails to connect
  const w = world(httpProvider("http://127.0.0.1:9"));
  const out = await refund(w.fx, request("re_1", 2500n), (t) => save("down", t));
  assert.deepEqual(out, { tag: "failed", reason: "the provider was unavailable 3 times" });
  assert.deepEqual(w.slept, [1000, 2000]);
  assert.equal(w.payments.get("pay_1")?.refundedCents, 1000n);
});

test("a trace is recorded even when an effect throws", async () => {
  const w = world({ refund: async () => { throw new Error("bug in the host"); } });
  let trace = "";
  await assert.rejects(refund(w.fx, request("re_1", 2500n), (t) => (trace = t)), /bug in the host/);
  save("in-flight", trace);
  const steps = (JSON.parse(trace) as { steps: { step: { request?: { tag: string } } }[] }).steps;
  assert.equal(steps.at(-1)?.step.request?.tag, "providerRefund");
});

// An incident: someone edited the generated `resume` by hand in production,
// to wait 1.5 s instead of 1 s after a failed attempt. The host records what
// it actually did; `leanto replay` (run.sh) finds the step where that differs
// from the Lean model.
test("a host running hand-edited generated code still records its trace", async () => {
  const patched = (s: State, r: Response): rt.Step<State, Request, Outcome> => {
    const next = resume(s, r);
    return next.tag === "await" && next.request.tag === "sleep" ? { ...next, request: { tag: "sleep", ms: 1500n } } : next;
  };
  const run = new rt.WorkflowRecorder("Refund.workflow", { start, resume: patched }, {
    input: RefundRequestCodec,
    step: Leanto_StepCodec(StateCodec, RequestCodec, OutcomeCodec),
    response: ResponseCodec,
  });
  const answers: Response[] = [
    { tag: "payment", payment: { id: "pay_1", customer: "cus_1", amountCents: 5000n, refundedCents: 0n } },
    { tag: "provider", result: { tag: "unavailable" } },
    { tag: "timerFired" },
  ];
  let step = run.start(request("re_9", 2500n));
  for (const a of answers) if (step.tag === "await") step = run.resume(step.state, a);
  save("patched", run.text());
  assert.equal(step.tag, "await");
});
