// The worked database-row adapter: db/schema.sql, the Account <-> row mapping,
// and the SQLite store. Lean computes the account values (via the generated
// code); the tests check the adapter round trip, schema drift detection and
// that corrupt rows are rejected rather than coerced.
import { test } from "node:test";
import assert from "node:assert/strict";
import { openAccount } from "../../gen/ts/Billing/Account.ts";
import { parseDate } from "../../gen/ts/Billing/Calendar.ts";
import { catalog, taxRates } from "../../gen/ts/Billing/Sim.ts";
import {
  ACCOUNT_COLUMNS,
  ACCOUNT_FIELD_COLUMNS,
  ACCOUNT_TABLE,
  accountToRow,
  checkAccountMapping,
  rowToAccount,
} from "./account_adapter.ts";
import { SqliteAccountStore, accountSchemaSql, openAccountDb } from "./account_db.ts";
import { checkTable, parseCreateTable } from "./sql_schema.ts";
import { apply } from "./billing.ts";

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

test("db/schema.sql matches the accounts adapter and every Account field", () => {
  assert.deepEqual(checkTable(accountSchemaSql(), ACCOUNT_TABLE), []);
  assert.deepEqual(checkAccountMapping(), []);
  const parsed = parseCreateTable(accountSchemaSql(), "accounts");
  assert.equal(parsed.strict, true);
  assert.deepEqual(parsed.columns.map((c) => c.name), Object.keys(ACCOUNT_COLUMNS));
  const [a] = team();
  assert.deepEqual(Object.keys(accountToRow(a)).sort(), Object.keys(ACCOUNT_COLUMNS).sort());
  assert.deepEqual(Object.keys(ACCOUNT_FIELD_COLUMNS).sort(), [
    "credit", "currency", "id", "invoices", "nextNumber", "sub", "tax", "today",
  ]);
});

test("the schema checker catches renames, type changes, nullability and extra columns", () => {
  const base = accountSchemaSql();
  const renamed = base.replace(/\btax_region\b/g, "region");
  let errors = checkTable(renamed, ACCOUNT_TABLE);
  assert.ok(errors.some((e) => e.includes("accounts.tax_region: missing column")));
  assert.ok(errors.some((e) => e.includes("accounts.region: column is not mapped")));

  const retyped = base.replace(/credit_cents\s+INTEGER/, "credit_cents TEXT");
  errors = checkTable(retyped, ACCOUNT_TABLE);
  assert.ok(errors.some((e) => e.includes("accounts.credit_cents: type is TEXT, expected INTEGER")));

  const nullable = base.replace(/tax_mode\s+TEXT\s+NOT NULL/, "tax_mode TEXT");
  errors = checkTable(nullable, ACCOUNT_TABLE);
  assert.ok(errors.some((e) => e.includes("accounts.tax_mode: must be NOT NULL")));

  const extra = base.replace(") STRICT;", ", created_at TEXT\n) STRICT;");
  errors = checkTable(extra, ACCOUNT_TABLE);
  assert.ok(errors.some((e) => e.includes("accounts.created_at: column is not mapped")));

  const notStrict = base.replace(" STRICT;", ";");
  errors = checkTable(notStrict, ACCOUNT_TABLE);
  assert.ok(errors.some((e) => e.includes("table must be STRICT")));
});

test("an account survives the SQLite store through the row adapter", () => {
  const db = openAccountDb();
  const store = new SqliteAccountStore(db);
  const [a0] = team();
  store.save(a0);
  assert.deepEqual(store.load("acct-1"), a0);
  assert.deepEqual(store.ids(), ["acct-1"]);

  const [a1] = apply(a0, { tag: "advance", day: day("2026-01-30") });
  store.save(a1);
  assert.deepEqual(store.load("acct-1"), a1);

  const [a2] = apply(a1, { tag: "advance", day: day("2026-02-28") });
  store.save(a2);
  assert.deepEqual(store.load("acct-1"), a2);

  const row = db.prepare("SELECT * FROM accounts WHERE id = ?").get("acct-1") as Record<string, unknown>;
  assert.equal(row.currency, "usd");
  assert.equal(typeof row.credit_cents, "number");
  assert.equal(typeof row.subscription_json, "string");
  assert.deepEqual(Object.keys(row).sort(), Object.keys(ACCOUNT_COLUMNS).sort());
});

test("malformed rows and oversized integers are rejected, not coerced", () => {
  const [a] = team();
  const row = accountToRow(a);
  assert.throws(() => rowToAccount({ ...row, credit_cents: -1 }), /credit_cents: expected a non-negative safe INTEGER/);
  assert.throws(() => rowToAccount({ ...row, tax_mode: "bogus" }), /mode/);
  assert.throws(() => rowToAccount({ ...row, subscription_json: "{}" }), /sub/);
  assert.throws(() => rowToAccount({ ...row, invoices_json: "not json" }), /invoices_json: invalid JSON/);
  assert.throws(() => accountToRow({ ...a, credit: 1n << 60n }), /outside the safe integer range/);

  const db = openAccountDb();
  const store = new SqliteAccountStore(db);
  store.save(a);
  db.prepare("UPDATE accounts SET subscription_json = '{}' WHERE id = ?").run(a.id);
  assert.throws(() => store.load(a.id), /sub/);
});
