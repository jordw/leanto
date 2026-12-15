[← README](../README.md)

# Adapters: database rows and the generated types

The rules live in Lean; a host usually loads and saves a database row. An
adapter is the small boundary layer that maps a row to the generated type and
back, and a schema check keeps that mapping honest when either side changes.

The worked example is the TypeScript host of
[`apps/billing/`](../apps/billing/):

| File | What it does |
|---|---|
| [`apps/billing/db/schema.sql`](../apps/billing/db/schema.sql) | the `accounts` table: scalar fields as columns, nested `Subscription`/`List Invoice` as canonical JSON `TEXT` columns, `STRICT` |
| [`apps/billing/host/ts/account_adapter.ts`](../apps/billing/host/ts/account_adapter.ts) | `rowToAccount` / `accountToRow`, plus the declared column types and Lean-field-to-column mapping |
| [`apps/billing/host/ts/account_db.ts`](../apps/billing/host/ts/account_db.ts) | a `SqliteAccountStore` using Node's built-in `node:sqlite` |
| [`apps/billing/host/ts/sql_schema.ts`](../apps/billing/host/ts/sql_schema.ts) | the small `CREATE TABLE` reader used by the drift check |
| [`apps/billing/host/ts/schema_check.ts`](../apps/billing/host/ts/schema_check.ts) | fails when the schema and the adapter disagree; `apps/billing/run.sh` runs it |
| [`apps/billing/host/ts/adapter.test.ts`](../apps/billing/host/ts/adapter.test.ts) | round trip through SQLite, schema drift, and malformed rows |

## The pattern

1. **Declare the table** in your schema (the reader understands the subset a
   mapping needs: `CREATE TABLE`, column names, types, `NOT NULL`,
   `PRIMARY KEY`, `STRICT`).
2. **Map scalar fields to columns** with the database's naming
   (`tax_region`, `credit_cents`, ...). Keep nested structures, lists and maps
   in canonical JSON columns, encoded and decoded by the generated codecs.
   Those codecs already validate enums, refinements, `Fin`/`Vector`/proof
   fields and nested values, and give Lean's error and JSON path; the adapter
   only converts the column representation (`TEXT`, `INTEGER`) to the
   generated type's representation (`string`, `bigint`, JSON text).
3. **Declare the mapping next to the adapter** (`ACCOUNT_COLUMNS`,
   `ACCOUNT_FIELD_COLUMNS`, `ACCOUNT_TABLE` in the example). TypeScript
   checks the field mapping against the generated `Account` type, so adding a
   Lean field fails `tsc` until the adapter is updated.
4. **Check the schema in CI** with `schema_check.ts` (or the same
   `checkTable`/`checkAccountMapping` on your schema). It reports a renamed
   or missing column, a type or nullability change, and a column the adapter
   does not map; it exits 1.
5. **Test the round trip and bad input**: save a generated value, load it,
   compare with `deepEqual`; corrupt a row (bad JSON, bad enum, negative
   count, oversized integer) and assert the load throws rather than
   coercing.

`node:sqlite` is experimental in Node 24 and prints an `ExperimentalWarning`
when imported; the store is plain SQL otherwise, and a host with its own
database client can use `rowToAccount`/`accountToRow` directly.

## Limits

- The adapter is hand-written today; the mapping is checked, not generated.
  Generating the adapter (and its schema check) from a Lean-side mapping
  declaration is a next step. The rules above are the shape that generator
  should emit.
- `INTEGER` columns hold JavaScript safe integers (`2^53 - 1`): the adapter
  rejects a `Nat` outside that range instead of losing precision. Use a
  `TEXT` column (decimal digits) for values that can exceed it.
- The schema reader is intentionally a small SQLite/ANSI subset; a host
  with a different schema format writes the equivalent `checkTable` check
  over its parsed schema.
- Nested values are canonical leanto JSON (Lean field names, `Nat` as digit
  strings). That is the same encoding `leanto gen` writes for every language;
  keep a canonical JSON column if other services read it, or map the nested
  tables explicitly when they need their own columns.

## Other languages

The same split works in every target: scalar columns to the language's own
generated fields (`bigint`/`int`/`Integer`/`Nat`), nested values through the
generated codecs, and a schema check over the same `db/schema.sql`. The
example keeps the TypeScript host because it is the one with a real database
driver in the dev image; Ruby's `RenewalJob` keeps its in-memory store.
