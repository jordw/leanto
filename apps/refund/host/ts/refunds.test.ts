// The TypeScript host end to end: an in-memory database, a fake clock and
// mailbox, and a payment provider over real HTTP (a node:http server on a
// free port) that fails the first two calls with 503 and keeps idempotency
// keys, as real providers do.
import { test } from "node:test";
import assert from "node:assert/strict";
import { createServer, type Server } from "node:http";
import type { AddressInfo } from "node:net";
import type { Payment } from "../../gen/ts/Refund/Workflow.ts";
import { httpProvider, refund, settle, type Effects } from "./refunds.ts";

/** A provider that answers 503 `failFirst` times, then refunds, once per
idempotency key; the answers to the next `loseNext` calls are lost. */
async function provider(failFirst: number, loseNext = 0): Promise<{ server: Server; base: string; calls: string[]; refunds: Map<string, string> }> {
  const calls: string[] = [];
  const refunds = new Map<string, string>();
  const server = createServer((req, res) => {
    let body = "";
    req.on("data", (c: Buffer) => (body += c.toString()));
    req.on("end", () => {
      const key = String(req.headers["idempotency-key"]);
      if (req.method === "GET") {
        const id = refunds.get(new URL(String(req.url), "http://provider").searchParams.get("key") ?? "");
        res.end(JSON.stringify(id === undefined ? [] : [{ id }]));
        return;
      }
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
        if (calls.length <= failFirst + loseNext) req.socket.destroy();
        else res.end(JSON.stringify({ id: refunds.get(key) }));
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
  const recorded = new Set<string>();
  const slept: number[] = [];
  const mail: string[] = [];
  const fx: Effects = {
    loadPayment: async (id) => payments.get(id) ?? null,
    recordRefund: async (r) => {
      const p = payments.get(r.paymentId);
      if (p === undefined) throw new Error(`no payment ${r.paymentId}`);
      if (recorded.has(r.refundId)) return;
      recorded.add(r.refundId);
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
    const out = await refund(w.fx, request("re_1", 2500n));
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
    const out = await refund(w.fx, request("re_2", 1500n));
    assert.deepEqual(out, { tag: "rejected", reason: "at most 1000 cents of payment pay_1 can be refunded" });
    assert.deepEqual(p.calls, ["re_1"]);
  } finally {
    p.server.close();
  }
});

test("the provider down: not known after three calls, nothing recorded", async () => {
  // nothing listens on this port: every call fails to connect
  const w = world(httpProvider("http://127.0.0.1:9"));
  const out = await refund(w.fx, request("re_1", 2500n));
  assert.deepEqual(out, { tag: "unsettled", reason: "the provider was unavailable 3 times" });
  assert.deepEqual(w.slept, [1000, 2000]);
  assert.equal(w.payments.get("pay_1")?.refundedCents, 1000n);
});

test("refunded, but every answer lost: unsettled, not failed; settled later", async () => {
  const p = await provider(0, 3);
  try {
    const w = world(httpProvider(p.base));
    const r = request("re_1", 2500n);
    assert.deepEqual(await refund(w.fx, r), { tag: "unsettled", reason: "the provider was unavailable 3 times" });
    assert.deepEqual([...p.refunds], [["re_1", "pr_1"]]);
    assert.equal(w.payments.get("pay_1")?.refundedCents, 1000n);
    for (let again = 0; again < 2; again++) {
      assert.deepEqual(await settle(w.fx, r), { tag: "refunded", providerRef: "pr_1" });
      assert.equal(w.payments.get("pay_1")?.refundedCents, 3500n);
    }
    assert.equal(p.calls.length, 3);
    assert.equal(w.mail[0], "cus_1: We are still checking whether your refund for payment pay_1 went through, and will write again.");
    assert.equal(w.mail[1], "cus_1: We refunded 2500 cents of payment pay_1.");
  } finally {
    p.server.close();
  }
});

test("never refunded: settled as failed; a provider that is down settles nothing", async () => {
  const p = await provider(3);
  try {
    const w = world(httpProvider(p.base));
    const r = request("re_1", 2500n);
    assert.equal((await refund(w.fx, r)).tag, "unsettled");
    const down = world(httpProvider("http://127.0.0.1:9"));
    assert.deepEqual(await settle(down.fx, r), { tag: "unsettled", reason: "the provider was unavailable" });
    assert.deepEqual(await settle(w.fx, r), { tag: "failed", reason: "the provider has no such refund" });
    assert.equal(w.payments.get("pay_1")?.refundedCents, 1000n);
  } finally {
    p.server.close();
  }
});

test("a call with the same key under way, or too many calls, is no refusal", async () => {
  for (const [status, tag] of [[409, "unavailable"], [429, "unavailable"], [402, "declined"]] as const) {
    const server = createServer((_, res) => void res.writeHead(status).end("{}"));
    await new Promise<void>((ok) => server.listen(0, "127.0.0.1", ok));
    try {
      const { refund: call } = httpProvider(`http://127.0.0.1:${(server.address() as AddressInfo).port}`);
      assert.equal((await call("pay_1", 1n, "re_1")).tag, tag, String(status));
    } finally {
      server.close();
    }
  }
});
