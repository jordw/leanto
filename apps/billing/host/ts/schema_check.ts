// Check db/schema.sql against the accounts adapter. A host runs this in CI
// (apps/billing/run.sh calls it) so a column rename, type change or new
// unmapped column fails before the store reaches production.
import { ACCOUNT_TABLE, checkAccountMapping } from "./account_adapter.ts";
import { accountSchemaSql } from "./account_db.ts";
import { checkTable } from "./sql_schema.ts";

const errors = [
  ...checkTable(accountSchemaSql(), ACCOUNT_TABLE),
  ...checkAccountMapping(),
];

if (errors.length > 0) {
  for (const e of errors) console.error(`schema: ${e}`);
  process.exit(1);
}
console.log("schema: db/schema.sql matches the accounts adapter");
