// The TypeScript host's plumbing: storage round trips through the generated
// JSON codecs, previews change nothing, errors surface as exceptions.
import { test } from "node:test";
import assert from "node:assert/strict";
import { openAccount } from "../../gen/ts/Billing/Account.ts";
import { parseDate } from "../../gen/ts/Billing/Calendar.ts";
import { catalog, taxRates } from "../../gen/ts/Billing/Sim.ts";
import { AccountStore, BillingError, apply, previewChange } from "./billing.ts";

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
  if ("error" in r) throw new Error(r.error);
  return r.ok;
}

test("an account survives the JSON store unchanged", () => {
  const store = new AccountStore();
  const [a] = team();
  store.save(a);
  assert.deepEqual(store.load("acct-1"), a);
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
