// The database-row adapter for the billing host: Billing.Account (generated
// from apps/billing/Billing/Account.lean) <-> one row of db/schema.sql's
// `accounts` table.
//
// Scalar fields are columns (with the snake_case database names); the nested
// Subscription and List Invoice are canonical JSON in TEXT columns, encoded
// and decoded by the generated codecs, so every field, enum, refinement and
// nested value is still checked with Lean's message and JSON path.
import type { Account } from "../../gen/ts/Billing/Account.ts";
import { encodeSubscription } from "../../gen/ts/Billing/Account.codec.ts";
import { decodeAccount } from "../../gen/ts/Billing/Account.codec.ts";
import { encodeInvoice } from "../../gen/ts/Billing/Invoice.codec.ts";
import * as rt from "../../gen/ts/runtime.ts";
import type { ColumnSpec, TableSpec } from "./sql_schema.ts";

/** The columns the adapter reads and writes, and what db/schema.sql says. */
export const ACCOUNT_COLUMNS = {
  id: { type: "TEXT", notNull: true, primaryKey: true },
  currency: { type: "TEXT", notNull: true },
  tax_region: { type: "TEXT", notNull: true },
  tax_bps: { type: "INTEGER", notNull: true },
  tax_mode: { type: "TEXT", notNull: true },
  credit_cents: { type: "INTEGER", notNull: true },
  subscription_json: { type: "TEXT", notNull: true },
  invoices_json: { type: "TEXT", notNull: true },
  next_number: { type: "INTEGER", notNull: true },
  today: { type: "INTEGER", notNull: true },
} as const satisfies Record<string, ColumnSpec>;

export const ACCOUNT_TABLE = {
  name: "accounts",
  strict: true,
  columns: ACCOUNT_COLUMNS,
} as const satisfies TableSpec;

/** One `accounts` row as node:sqlite returns it. */
export interface AccountRow {
  readonly id: string;
  readonly currency: string;
  readonly tax_region: string;
  readonly tax_bps: number;
  readonly tax_mode: string;
  readonly credit_cents: number;
  readonly subscription_json: string;
  readonly invoices_json: string;
  readonly next_number: number;
  readonly today: number;
}

/**
 * Which database columns carry each field of Billing.Account. TypeScript
 * checks the left side against the generated Account type, so a new Lean
 * field makes tsc fail until this table and the adapter are updated.
 */
export const ACCOUNT_FIELD_COLUMNS = {
  id: ["id"],
  currency: ["currency"],
  tax: ["tax_region", "tax_bps", "tax_mode"],
  credit: ["credit_cents"],
  sub: ["subscription_json"],
  invoices: ["invoices_json"],
  nextNumber: ["next_number"],
  today: ["today"],
} as const satisfies Record<keyof Account, readonly (keyof typeof ACCOUNT_COLUMNS)[]>;

/** Errors when the generated type's fields and the columns do not agree. */
export function checkAccountMapping(): string[] {
  const errors: string[] = [];
  const mapped = new Set<string>();
  for (const cols of Object.values(ACCOUNT_FIELD_COLUMNS)) {
    for (const c of cols) mapped.add(c);
  }
  for (const col of Object.keys(ACCOUNT_COLUMNS)) {
    if (!mapped.has(col)) errors.push(`accounts.${col}: column is not mapped to an Account field`);
  }
  return errors;
}

function text(v: unknown, column: string): string {
  if (typeof v !== "string") {
    throw new TypeError(`accounts.${column}: expected TEXT, got ${v === null ? "NULL" : typeof v}`);
  }
  return v;
}

function nat(v: unknown, column: string): string {
  if (typeof v !== "number" || !Number.isSafeInteger(v) || v < 0) {
    throw new TypeError(`accounts.${column}: expected a non-negative safe INTEGER, got ${String(v)}`);
  }
  return String(v);
}

function jsonText(v: unknown, column: string): rt.Json {
  const s = text(v, column);
  try {
    return JSON.parse(s) as rt.Json;
  } catch {
    throw new TypeError(`accounts.${column}: invalid JSON text`);
  }
}

/** Decode one database row into Billing.Account, with the generated checks. */
export function rowToAccount(row: AccountRow): Account {
  return decodeAccount({
    id: text(row.id, "id"),
    currency: text(row.currency, "currency"),
    tax: {
      region: text(row.tax_region, "tax_region"),
      bps: nat(row.tax_bps, "tax_bps"),
      mode: text(row.tax_mode, "tax_mode"),
    },
    credit: nat(row.credit_cents, "credit_cents"),
    sub: jsonText(row.subscription_json, "subscription_json"),
    invoices: jsonText(row.invoices_json, "invoices_json"),
    nextNumber: nat(row.next_number, "next_number"),
    today: nat(row.today, "today"),
  });
}

/** Encode Billing.Account as one database row (throws if it does not fit). */
export function accountToRow(a: Account): AccountRow {
  return {
    id: a.id,
    currency: a.currency,
    tax_region: a.tax.region,
    tax_bps: rt.toNumber(a.tax.bps),
    tax_mode: a.tax.mode,
    credit_cents: rt.toNumber(a.credit),
    subscription_json: rt.stringifyJson(encodeSubscription(a.sub)),
    invoices_json: rt.stringifyJson(a.invoices.map(encodeInvoice)),
    next_number: rt.toNumber(a.nextNumber),
    today: rt.toNumber(a.today),
  };
}
