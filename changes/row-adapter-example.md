---
section: Added
---
- A worked database-row adapter in `apps/billing`: `db/schema.sql` declares
  the `accounts` table, the TypeScript host maps rows to and from the
  generated `Billing.Account` through the generated codecs
  (`host/ts/account_adapter.ts`) and a SQLite store (`account_db.ts`), and
  `host/ts/schema_check.ts` fails when the schema and the adapter mapping
  disagree (column rename, type, nullability, extra/unmapped column). Tests
  cover the SQLite round trip, schema drift and malformed/oversized rows;
  docs/adapters.md describes the pattern and its limits.
