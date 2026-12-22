// The TypeScript host's plumbing: storage round trips through
// JSON, previews change nothing, errors surface as exceptions.
import { test } from "node:test";
import assert from "node:assert/strict";
import { catalog, openAccount, parseDate, taxRates } from "../../gen/ts/Billing.ts";
import { AccountStore, BillingError, apply, previewChange } from "./billing.ts";
import { accountFromJson, toJson } from "./account_json.ts";

function day(s: string): bigint {
  const d = parseDate(s);
  if (d === null) throw new Error(`bad date ${s}`);
  return d;
}

function team() {
  const plan = catalog().find((p) => p.id === "team-m");
  const tax = taxRates().find((t) => t.region === "US-NY");
  if (plan === undefined || tax === undefined) throw new Error("catalog");
  const r = openAccount("acct-1", "usd", tax, plan, 4n, day("2026-01-15"));
  if (r.tag === "error") throw new Error(r.a);
  return [r.a[0], r.a[1]] as const;
}

test("an account survives the JSON store unchanged", () => {
  const store = new AccountStore();
  const [a] = team();
  store.save(a);
  assert.deepEqual(store.load("acct-1"), a);
});

test("a stored account that is damaged is an error that says where", () => {
  const [a] = team();
  const text = toJson(a);
  assert.deepEqual(accountFromJson(text), a);
  const damaged = (from: string, to: string) => {
    assert.ok(text.includes(from));
    return () => accountFromJson(text.replace(from, to));
  };
  assert.throws(damaged('"currency":"usd"', '"currency":"xyz"'), /account\.currency: expected one of usd/);
  assert.throws(damaged('"seats":"4"', '"seats":4'), /account\.sub\.seats: expected a natural number/);
  assert.throws(damaged('"seats":"4"', '"seats":"-4"'), /account\.sub\.seats/);
  assert.throws(damaged('"seats":"4",', ""), /account\.sub\.seats/);
  assert.throws(damaged('"kind":"period"', '"kind":"constructor"'), /account\.invoices\[0\]\.lines\[0\]\.kind/);
});

test("coupons, each with its own fields, survive the JSON store", () => {
  const [a] = team();
  for (const kind of [{ tag: "percent", bps: 1500n }, { tag: "amount", cents: 500n }] as const) {
    for (const duration of [{ tag: "once" }, { tag: "repeating", cycles: 3n }, { tag: "forever" }] as const) {
      const [b] = apply(a, { tag: "applyCoupon", coupon: { code: "SAVE", kind, duration } });
      assert.notEqual(b.sub.coupon, null);
      assert.deepEqual(accountFromJson(toJson(b)), b);
      assert.throws(() => accountFromJson(toJson(b).replace(`"tag":"${kind.tag}"`, '"tag":"toString"')), /sub\.coupon\.kind\.tag/);
    }
  }
});

test("a preview shows the prorated invoice and changes nothing", () => {
  const [a0] = team();
  const [a] = apply(a0, { tag: "advance", day: day("2026-01-30") });
  const before = structuredClone(a);
  const p = previewChange(a, "business-m", 8n);
  assert.deepEqual(a, before);
  assert.ok(p.lines.some((l) => l.description.startsWith("Unused time on Team, 4 seats")));
  assert.ok(p.lines.some((l) => l.description.startsWith("Remaining time on Business, 8 seats")));
  assert.match(p.dueNow, /^\$\d[\d,]*\.\d\d$/);
});

test("the generated code's errors reach the caller", () => {
  const [a] = team();
  assert.throws(() => apply(a, { tag: "advance", day: 0n }), BillingError);
  assert.throws(() => previewChange(a, "euro-m", 4n), /priced in EUR/);
});
