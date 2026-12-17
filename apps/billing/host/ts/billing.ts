// The TypeScript side of a billing app: the thin shell around the generated
// code (gen/ts). It stores accounts as JSON, shows customers what a plan
// change would cost before they confirm it, and applies events. Every rule
// (proration, coupons, tax, credit, dunning) is in the generated code.
import { catalog, decodeAccount, encodeAccount, formatMoney, step, type Account, type Action, type Event, type Invoice } from "../../gen/ts/Billing.ts";
import { arrOfList } from "../../gen/ts/rt.ts";

/** Accounts kept as JSON text, as in a database column. */
export class AccountStore {
  private readonly rows = new Map<string, string>();
  save(a: Account): void { this.rows.set(a.id, encodeAccount(a)); }
  load(id: string): Account {
    const row = this.rows.get(id);
    if (row === undefined) throw new Error(`no account ${id}`);
    const r = decodeAccount(row);
    if (r.tag === "error") throw new Error(`account ${id}: ${r.a}`);
    return r.a;
  }
}

export class BillingError extends Error {}

/** Apply `e`, or throw with the generated code's reason. */
export function apply(a: Account, e: Event): readonly [Account, readonly Action[]] {
  const r = step(a, e);
  if (r.tag === "error") throw new BillingError(r.a);
  return [r.a[0], arrOfList(r.a[1])];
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
  const plan = arrOfList(catalog()).find((p) => p.id === planId);
  if (plan === undefined) throw new BillingError(`no plan ${planId}`);
  let [next] = apply(a, { tag: "changePlan", plan });
  if (seats !== next.sub.seats) [next] = apply(next, { tag: "changeSeats", seats });
  const fresh: readonly Invoice[] = arrOfList(next.invoices).slice(arrOfList(a.invoices).length);
  const money = (c: bigint) => formatMoney(a.currency, c);
  return {
    lines: fresh.flatMap((inv) => arrOfList(inv.lines).map((l) => ({ description: l.description, amount: money(l.amount) }))),
    total: money(fresh.reduce((s, inv) => s + inv.total, 0n)),
    dueNow: money(fresh.reduce((s, inv) => s + inv.amountDue, 0n)),
    creditAfter: money(next.credit),
  };
}
