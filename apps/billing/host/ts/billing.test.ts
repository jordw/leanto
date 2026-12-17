// The TypeScript host's plumbing: storage round trips through the generated
// JSON codecs, previews change nothing, errors surface as exceptions.
import { test } from "node:test";
import assert from "node:assert/strict";
import { catalog, openAccount, parseDate, taxRates } from "../../gen/ts/Billing.ts";
import { arrOfList } from "../../gen/ts/rt.ts";
import { AccountStore, BillingError, apply, previewChange } from "./billing.ts";

function day(s: string): bigint {
  const d = parseDate(s);
  if (d === null) throw new Error(`bad date ${s}`);
  return d;
}

function team() {
  const plan = arrOfList(catalog()).find((p) => p.id === "team-m");
  const tax = arrOfList(taxRates()).find((t) => t.region === "US-NY");
  if (plan === undefined || tax === undefined) throw new Error("catalog");
  const r = openAccount("acct-1", "usd", tax, plan, 4n, day("2026-01-15"));
  if (r.tag === "error") throw new Error(r.a);
  return [r.a[0], arrOfList(r.a[1])] as const;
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
