import Billing.Account

/-!
# A simulated customer base

Seeded runs of accounts through years of renewals, plan and seat changes,
coupons, cancellations, refunds and failed payments, with a pseudo-random
payment provider. Lean runs them to make the conformance vectors; the
generated code in every language must reproduce each run exactly, and the
host apps use the same catalogue.
-/

namespace Billing

@[leanto] def nextSeed (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

@[leanto] def catalog : List Plan := [
  { id := "starter-m", name := "Starter", currency := .usd, interval := .month,
    basePrice := 900, seatPrice := 0, includedSeats := 1, trialDays := 14 },
  { id := "team-m", name := "Team", currency := .usd, interval := .month,
    basePrice := 2900, seatPrice := 1200, includedSeats := 3, trialDays := 0 },
  { id := "team-y", name := "Team (yearly)", currency := .usd, interval := .year,
    basePrice := 29000, seatPrice := 12000, includedSeats := 3, trialDays := 0 },
  { id := "business-m", name := "Business", currency := .usd, interval := .month,
    basePrice := 9900, seatPrice := 1999, includedSeats := 5, trialDays := 0 },
  { id := "euro-m", name := "Team (EUR)", currency := .eur, interval := .month,
    basePrice := 2700, seatPrice := 1100, includedSeats := 3, trialDays := 0 }]

@[leanto] def coupons : List Coupon := [
  { code := "WELCOME25", kind := .percent 2500, duration := .repeating 3 },
  { code := "TENOFF", kind := .amount 1000, duration := .once },
  { code := "NONPROFIT", kind := .percent 5000, duration := .forever },
  { code := "THIRD", kind := .percent 3333, duration := .repeating 2 }]

@[leanto] def taxRates : List TaxRate := [
  { region := "US-OR", bps := 0, mode := .exclusive },
  { region := "US-NY", bps := 888, mode := .exclusive },
  { region := "GB", bps := 2000, mode := .inclusive },
  { region := "DE", bps := 1900, mode := .inclusive }]

@[leanto] structure Run where
  account : Account
  seed : UInt64
  /-- Charges the host still has to report on. -/
  pending : List Nat
  events : Nat := 0
  errors : List String := []
  actions : Nat := 0
  deriving Repr, Inhabited

/-- Apply `e`; an error is recorded and changes nothing. -/
@[leanto] def Run.apply (r : Run) (e : Event) : Run :=
  match step r.account e with
  | .ok (a, acts) =>
    let charged := acts.filterMap fun
      | .charge n _ => some n
      | .notify _ => none
    { r with account := a, pending := r.pending ++ charged, events := r.events + 1,
             actions := r.actions + acts.length }
  | .error msg => { r with errors := r.errors ++ [msg], events := r.events + 1 }

@[leanto] def pick (xs : List α) [Inhabited α] (r : Nat) : α := xs[r % xs.length]!

/-- One simulated day or action. -/
@[leanto] def Run.tick (failPct : Nat) (r : Run) : Run :=
  let s1 := nextSeed r.seed
  let s2 := nextSeed s1
  let x := (s1 >>> 33).toNat
  let y := (s2 >>> 33).toNat
  let r := { r with seed := s2 }
  match r.pending with
  | n :: rest =>
    -- the payment provider answers the oldest charge
    let r := { r with pending := rest }
    if x % 100 < failPct then r.apply (.paymentFailed n) else r.apply (.paymentSucceeded n)
  | [] =>
    let k := x % 100
    if k < 60 then r.apply (.advance (r.account.today + 1 + y % 20))
    else if k < 70 then r.apply (.changePlan (pick catalog y))
    else if k < 74 then r.apply (.changeSeats (1 + y % 12))
    else if k < 78 then r.apply (.change (pick catalog y) (1 + y % 12))
    else if k < 85 then r.apply (.applyCoupon (pick coupons y))
    else if k < 86 then r.apply (.cancel (y % 4 != 0))
    else if k < 90 then r.apply .resume
    else
      let paid := r.account.invoices.filter (·.status == .paid)
      if paid.isEmpty then r.apply (.advance (r.account.today + 1))
      else
        let inv := pick paid y
        r.apply (.refund inv.number (1 + y % (inv.amountPaid + 50)))

@[leanto] def Run.run (failPct : Nat) (r : Run) : Nat → Run
  | 0 => r
  | k + 1 => Run.run failPct (r.tick failPct) k

/-- A run of `steps` ticks from a new account on 2026-01-31 (the end of a
month, so renewals clamp). -/
@[leanto] def simulate (seed : UInt64) (failPct : Nat) (steps : Nat) : Run :=
  let plan := pick catalog seed.toNat
  let tax := pick taxRates (seed.toNat / 7)
  let r : Run := { account := default, seed, pending := [] }
  match openAccount s!"acct-{seed}" plan.currency tax plan (1 + seed.toNat % 8) 20484 with
  | .ok (a, acts) =>
    let charged := acts.filterMap fun
      | .charge n _ => some n
      | .notify _ => none
    Run.run failPct { r with account := a, pending := charged } steps
  | .error msg => { r with errors := [msg] }

/-! ## A run, written out

Everything a run produced, one fact per line: the conformance vectors
compare this text, so every amount, status, date and message is checked. -/

@[leanto] def Invoice.summary (inv : Invoice) : String :=
  let head := s!"invoice {inv.number} {(Date.ofDays inv.day).toString} {inv.status.name} subtotal={inv.subtotal} discount={inv.discount} tax={inv.tax} total={inv.total} credit={inv.creditApplied} due={inv.amountDue} paid={inv.amountPaid} refunded={inv.refunded} {formatMoney inv.currency inv.total}"
  String.intercalate "\n" (head :: inv.lines.map fun l => s!"  {l.kind.name} {l.amount} {l.description}")

@[leanto] def Run.summary (r : Run) : String :=
  let a := r.account
  let s := a.sub
  let head := s!"account {a.id} {a.currency.code} {a.tax.region} {s.status.name} plan={s.plan.id} seats={s.seats} anchor={s.anchorDay} period={s.period.describe} today={(Date.ofDays a.today).toString} credit={a.credit} failed={s.failedAttempts} events={r.events} actions={r.actions} seed={r.seed}"
  let coupon := match s.coupon with
    | some c => [s!"coupon {c.code} cycles={s.couponCycles}"]
    | none => []
  String.intercalate "\n" ([head] ++ coupon ++ a.invoices.map (·.summary) ++ r.errors.map ("error " ++ ·))

end Billing
