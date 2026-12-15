# Billing: a realistic leanto app

Subscription billing, the way a SaaS company needs it, written in Lean,
specified and proved, and used from TypeScript and Ruby through the code
leanto generates. It is laid out as a host repository would lay out its own
logic: a Lake project that requires leanto, with generated code next to the
host code that calls it (a host repository commits it; this one generates
it in `run.sh`, as leanto's repository commits no generated code).

| Path | Contents |
|---|---|
| `Billing/Money.lean` | cents, half-to-even rounding, formatting |
| `Billing/Calendar.lean` | dates as day numbers, month arithmetic, `YYYY-MM-DD` parsing |
| `Billing/Plan.lean` | plans, seats, billing periods (kept on the anchor day), proration |
| `Billing/Invoice.lean` | coupons, tax (exclusive and inclusive), invoices, account credit, refunds |
| `Billing/Account.lean` | the subscription lifecycle: `step : Account → Event → Except String (Account × List Action)` |
| `Billing/Sim.lean` | a seeded customer simulator (and the catalogue the hosts use) |
| `Specs/`, `Proofs/` | what billing promises, and the proofs (`leanto check Specs Proofs`) |
| `gen/ts`, `gen/rb` | generated code, written by `run.sh` (not committed here) |
| `db/schema.sql` | the `accounts` table of the worked database-row adapter |
| `host/ts` | the TypeScript side: JSON storage through the generated codecs, a SQLite row adapter (`account_adapter.ts`, `account_db.ts`, `schema_check.ts`) checked against `db/schema.sql`, plan-change previews |
| `host/rb` | the Ruby side: a nightly `RenewalJob` driving renewals, charges and retries |
| `vectors/` | Lean's own runs of 122 simulated customers (`billing.json`, written by `run.sh`; its checksum is committed in `SHA256SUMS`), replayed in all six languages |
| `check/` | the replay harnesses (TS, Ruby, Python, Java, Go, Rust) |

The design in one paragraph: everything that happens to an account is an
`Event` (a day passing, a plan change, a payment outcome, a refund), and
`step` returns the new account plus the `Action`s for the host to perform
(charge this invoice, tell the customer that). The host owns storage, the
payment provider and email; the Lean owns every rule. A plan-change preview
is just a `step` whose result is not saved.

`bin/dev sh apps/billing/run.sh` (run by `bin/test`) builds and checks the
proofs, generates the code, recomputes the vectors (checked against
`vectors/SHA256SUMS`), replays them in all six languages under each language's strictest
checker, checks the TypeScript adapter against `db/schema.sql`
(`host/ts/schema_check.ts`), and runs the host tests. The demo site's
[Billing portal](../../demo/billing/page.html) runs the same generated
TypeScript in the browser. [docs/adapters.md](../../docs/adapters.md)
explains the adapter boundary and the schema check.

Out of scope for now: several currencies on one account, usage-based and
tiered pricing, time zones.
