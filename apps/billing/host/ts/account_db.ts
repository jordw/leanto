// A SQLite-backed Account store for the billing host: the worked database
// adapter. db/schema.sql is the table; account_adapter.ts maps rows to and
// from the generated Billing.Account; schema_check.ts checks the two agree.
import { readFileSync } from "node:fs";
import { DatabaseSync, type StatementSync } from "node:sqlite";
import type { Account } from "../../gen/ts/Billing/Account.ts";
import { ACCOUNT_COLUMNS, type AccountRow, accountToRow, rowToAccount } from "./account_adapter.ts";

const SCHEMA_URL = new URL("../../db/schema.sql", import.meta.url);

export function accountSchemaSql(): string {
  return readFileSync(SCHEMA_URL, "utf8");
}

/** An in-memory database with db/schema.sql applied. */
export function openAccountDb(): DatabaseSync {
  const db = new DatabaseSync(":memory:");
  db.exec(accountSchemaSql());
  return db;
}

const COLUMNS = Object.keys(ACCOUNT_COLUMNS) as (keyof AccountRow)[];
const UPDATE_COLUMNS = COLUMNS.filter((c) => c !== "id");

export class SqliteAccountStore {
  private readonly insert: StatementSync;
  private readonly select: StatementSync;
  private readonly list: StatementSync;

  constructor(db: DatabaseSync) {
    const names = COLUMNS.join(", ");
    const marks = COLUMNS.map(() => "?").join(", ");
    const updates = UPDATE_COLUMNS.map((c) => `${c} = excluded.${c}`).join(", ");
    this.insert = db.prepare(
      `INSERT INTO accounts (${names}) VALUES (${marks}) ON CONFLICT(id) DO UPDATE SET ${updates}`,
    );
    this.select = db.prepare(`SELECT ${names} FROM accounts WHERE id = ?`);
    this.list = db.prepare(`SELECT ${names} FROM accounts ORDER BY id`);
  }

  save(a: Account): void {
    const row = accountToRow(a);
    this.insert.run(...COLUMNS.map((c) => row[c]));
  }

  load(id: string): Account {
    const row = this.select.get(id) as unknown as AccountRow | undefined;
    if (row === undefined) throw new Error(`no account ${id}`);
    return rowToAccount(row);
  }

  ids(): string[] {
    const rows = this.list.all() as unknown as AccountRow[];
    return rows.map((r) => r.id);
  }
}
