// Accounts as JSON text, for the stores in this folder. JSON has no bigint,
// so the generated types' numbers are written as strings of digits. Reading
// checks every field: a stored value that is missing, of the wrong kind or
// not one of an enum's names is an error that says where, never a default.
import type { Account, Coupon, CouponDuration, DiscountKind, Invoice, Line, Plan, Subscription } from "../../gen/ts/Billing.ts";

/** Reads a value of type `A` from parsed JSON; `at` is where it is, for errors. */
type Read<A> = (v: unknown, at: string) => A;

function fail(at: string, want: string): never {
  throw new TypeError(`${at}: expected ${want}`);
}

const str: Read<string> = (v, at) => (typeof v === "string" ? v : fail(at, "a string"));
const bool: Read<boolean> = (v, at) => (typeof v === "boolean" ? v : fail(at, "true or false"));
const nat: Read<bigint> = (v, at) =>
  typeof v === "string" && /^(0|[1-9][0-9]*)$/.test(v) ? BigInt(v) : fail(at, "a natural number as a string");
const int: Read<bigint> = (v, at) =>
  typeof v === "string" && /^(0|-?[1-9][0-9]*)$/.test(v) ? BigInt(v) : fail(at, "an integer as a string");

function oneOf<A extends string>(...names: readonly A[]): Read<A> {
  return (v, at) => names.find((n) => n === v) ?? fail(at, `one of ${names.join(", ")}`);
}
function orNull<A>(read: Read<A>): Read<A | null> {
  return (v, at) => (v === null ? null : read(v, at));
}
function list<A>(read: Read<A>): Read<readonly A[]> {
  return (v, at) => (Array.isArray(v) ? v.map((x: unknown, i) => read(x, `${at}[${i}]`)) : fail(at, "a list"));
}
function fields(v: unknown, at: string): Record<string, unknown> {
  return typeof v === "object" && v !== null && !Array.isArray(v) ? (v as Record<string, unknown>) : fail(at, "an object");
}
/** Every field of `A` has a reader: a new Lean field makes tsc fail until it has one too. */
function record<A>(readers: { readonly [K in keyof A]-?: Read<A[K]> }): Read<A> {
  return (v, at) => {
    const o = fields(v, at);
    const out: Partial<A> = {};
    for (const k in readers) out[k] = readers[k](o[k], `${at}.${k}`);
    return out as A;
  };
}
/** Every constructor of `A` has a reader, by its tag. */
function union<A extends { readonly tag: string }>(readers: { readonly [T in A["tag"]]: Read<Extract<A, { readonly tag: T }>> }): Read<A> {
  return (v, at) => {
    const tag = fields(v, at)["tag"];
    if (typeof tag !== "string" || !Object.hasOwn(readers, tag)) return fail(`${at}.tag`, `one of ${Object.keys(readers).join(", ")}`);
    return readers[tag as A["tag"]](v, at);
  };
}
function tag<T extends string>(name: T): Read<T> {
  return oneOf(name);
}

const currency = oneOf("usd", "eur", "gbp");
const taxMode = oneOf("exclusive", "inclusive");
const plan = record<Plan>({
  id: str, name: str, currency, interval: oneOf("month", "year"),
  basePrice: nat, seatPrice: nat, includedSeats: nat, trialDays: nat,
});
const coupon = record<Coupon>({
  code: str,
  kind: union<DiscountKind>({
    percent: record({ tag: tag("percent"), bps: nat }),
    amount: record({ tag: tag("amount"), cents: nat }),
  }),
  duration: union<CouponDuration>({
    once: record({ tag: tag("once") }),
    repeating: record({ tag: tag("repeating"), cycles: nat }),
    forever: record({ tag: tag("forever") }),
  }),
});
const subscription = record<Subscription>({
  plan, seats: nat, period: record({ start: nat, stop: nat }), anchorDay: nat,
  status: oneOf("trialing", "active", "pastDue", "canceled"), cancelAtPeriodEnd: bool, coupon: orNull(coupon),
  couponCycles: nat, failedAttempts: nat, retryOn: orNull(nat),
});
const line = record<Line>({ kind: oneOf("period", "prorationCharge", "prorationCredit"), description: str, amount: int });
const invoice = record<Invoice>({
  number: nat, day: nat, currency, lines: list(line), subtotal: int, discount: int, tax: int, taxMode,
  total: int, creditApplied: nat, amountDue: nat, status: oneOf("open", "paid", "void"), amountPaid: nat, refunded: nat,
});
const account = record<Account>({
  id: str, currency, tax: record({ region: str, bps: nat, mode: taxMode }), credit: nat, sub: subscription,
  invoices: list(invoice), nextNumber: nat, today: nat,
});

/** JSON text of a generated value, its numbers as strings of digits. */
export function toJson(v: Account | Subscription | readonly Invoice[]): string {
  return JSON.stringify(v, (_key, x: unknown) => (typeof x === "bigint" ? x.toString() : x));
}

export function accountFromJson(text: string): Account {
  return account(JSON.parse(text), "account");
}
/** `v` (parsed JSON) as an account, checked. */
export function readAccount(v: unknown): Account {
  return account(v, "account");
}
