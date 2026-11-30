// The TypeScript side of a billing app: the thin shell around the generated
// code (gen/ts). It stores accounts as JSON, shows customers what a plan
// change would cost before they confirm it, and applies events. Every rule
// (proration, coupons, tax, credit, dunning) is in the generated code.
import { step, type Account, type Action, type Event } from "../../gen/ts/Billing/Account.ts";
import { decodeAccount, encodeAccount } from "../../gen/ts/Billing/Account.codec.ts";
import { formatMoney } from "../../gen/ts/Billing/Money.ts";
import { catalog } from "../../gen/ts/Billing/Sim.ts";
import type { Invoice } from "../../gen/ts/Billing/Invoice.ts";

/** Accounts kept as JSON text, as in a database column. */
export class AccountStore {
  private readonly rows = new Map<string, string>();
  save(a: Account): void { this.rows.set(a.id, JSON.stringify(encodeAccount(a))); }
  load(id: string): Account {
    const row = this.rows.get(id);
    if (row === undefined) throw new Error(`no account ${id}`);
    return decodeAccount(JSON.parse(row));
  }
}

export class BillingError extends Error {}

/** Apply `e`, or throw with the generated code's reason. */
export function apply(a: Account, e: Event): readonly [Account, readonly Action[]] {
  const r = step(a, e);
  if ("error" in r) throw new BillingError(r.error);
  return r.ok;
}

export interface Preview {
  readonly lines: readonly { readonly description: string; readonly amount: string }[];
  readonly total: string;
  readonly dueNow: string;
  readonly creditAfter: string;
}

/** What changing to `planId` with `seats` would invoice today, without
 * changing anything: `step` is a pure function, so a preview is just a step
 * whose result is not saved. */
export function previewChange(a: Account, planId: string, seats: bigint): Preview {
  const plan = catalog().find((p) => p.id === planId);
  if (plan === undefined) throw new BillingError(`no plan ${planId}`);
  let [next] = apply(a, { tag: "changePlan", plan });
  if (seats !== next.sub.seats) [next] = apply(next, { tag: "changeSeats", seats });
  const fresh: readonly Invoice[] = next.invoices.slice(a.invoices.length);
  const money = (c: bigint) => formatMoney(a.currency, c);
  return {
    lines: fresh.flatMap((inv) => inv.lines.map((l) => ({ description: l.description, amount: money(l.amount) }))),
    total: money(fresh.reduce((s, inv) => s + inv.total, 0n)),
    dueNow: money(fresh.reduce((s, inv) => s + inv.amountDue, 0n)),
    creditAfter: money(next.credit),
  };
}
