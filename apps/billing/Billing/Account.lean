import Billing.Invoice

/-!
# Accounts, subscriptions and dunning

An account has one subscription. Everything that happens to it is an
`Event`, applied by `step`, which returns the new account and the
`Action`s the host must perform: charge an invoice through the payment
provider, or tell the customer something. The host reports how a charge
went with `paymentSucceeded` / `paymentFailed`, and tells the account what
day it is with `advance` (a nightly job, or on every request).

Lifecycle:

* **Trial** (if the plan has trial days): no invoice until the trial ends.
* **Renewal**: when a period ends, the next one starts and is invoiced (a
  coupon applies to these invoices only, for as many as it lasts).
* **Plan and seat changes** are prorated by day (`Billing.prorate`) on an
  invoice of their own; a change of interval (monthly to yearly) credits the
  unused period and starts a new one that day.
* **Dunning**: a failed payment makes the subscription past due and retries
  after 3, then 5, then 7 days; a fourth failure cancels it and voids the
  invoice. Any successful payment makes it active again.
* **Cancelling** at the period end keeps it active until then; cancelling
  now ends it immediately, without a refund (refunds are explicit).
-/

namespace Billing

@[leanto] inductive Status
  | trialing | active | pastDue | canceled
  deriving BEq, DecidableEq, Repr, Inhabited

@[leanto] structure Subscription where
  plan : Plan
  seats : Nat
  period : Period
  /-- The day of the month periods end on (see `Billing.periodFrom`). -/
  anchorDay : Nat
  status : Status
  cancelAtPeriodEnd : Bool := false
  coupon : Option Coupon := none
  /-- Renewal invoices the coupon still applies to (`forever`: unused). -/
  couponCycles : Nat := 0
  failedAttempts : Nat := 0
  /-- The day the next retry of a failed payment is due. -/
  retryOn : Option Nat := none
  deriving BEq, Repr, Inhabited

@[leanto] structure Account where
  id : String
  currency : Currency
  tax : TaxRate
  /-- Credit owed to the customer, in cents, used before charging. -/
  credit : Nat
  sub : Subscription
  invoices : List Invoice
  nextNumber : Nat
  /-- The current day number (see `Billing.Date`). -/
  today : Nat
  deriving BEq, Repr, Inhabited

@[leanto] def Status.name : Status → String
  | .trialing => "trialing"
  | .active => "active"
  | .pastDue => "pastDue"
  | .canceled => "canceled"

@[leanto] inductive Action
  | charge (invoice : Nat) (amount : Nat)
  | notify (message : String)
  deriving BEq, Repr, Inhabited

@[leanto] inductive Event
  | advance (day : Nat)
  | changePlan (plan : Plan)
  | changeSeats (seats : Nat)
  /-- A new plan and seat count at once: one prorated invoice. -/
  | change (plan : Plan) (seats : Nat)
  | applyCoupon (coupon : Coupon)
  | cancel (atPeriodEnd : Bool)
  | resume
  | paymentSucceeded (invoice : Nat)
  | paymentFailed (invoice : Nat)
  | refund (invoice : Nat) (amount : Nat)
  deriving BEq, Repr, Inhabited

/-- Days to wait before retrying after the first, second and third failure. -/
@[leanto] def retryDelays : List Nat := [3, 5, 7]

/-- Failed payments that cancel a subscription. -/
@[leanto] def maxAttempts : Nat := retryDelays.length + 1

/-- The days a period covers, for invoice lines. -/
@[leanto] def Period.describe (p : Period) : String :=
  s!"{(Date.ofDays p.start).toString} – {(Date.ofDays (p.stop - 1)).toString}"

@[leanto] def seatsText (plan : Plan) (seats : Nat) : String :=
  if seats == 1 then s!"{plan.name}, 1 seat" else s!"{plan.name}, {seats} seats"

/-- Issue an invoice for `lines` (with the subscription's coupon if
`useCoupon`), and the charge for it if anything is due. -/
@[leanto] def Account.issue (a : Account) (lines : List Line) (useCoupon : Bool) :
    Account × List Action :=
  let coupon := if useCoupon then a.sub.coupon else none
  let (inv, credit) := buildInvoice a.nextNumber a.today a.currency lines coupon a.tax a.credit
  -- a coupon is used up by the renewal invoices it applies to
  let sub := match coupon with
    | some c =>
      match c.duration with
      | .forever => a.sub
      | _ =>
        if a.sub.couponCycles ≤ 1 then { a.sub with coupon := none, couponCycles := 0 }
        else { a.sub with couponCycles := a.sub.couponCycles - 1 }
    | none => a.sub
  let a := { a with credit, sub, invoices := a.invoices ++ [inv], nextNumber := a.nextNumber + 1 }
  (a, if inv.amountDue > 0 then [.charge inv.number inv.amountDue] else [])

/-- Open an account on `plan` on `day`: a trial, or the first invoice. -/
@[leanto] def openAccount (id : String) (currency : Currency) (tax : TaxRate) (plan : Plan)
    (seats : Nat) (day : Nat) : Except String (Account × List Action) :=
  if plan.currency != currency then
    .error s!"plan {plan.id} is priced in {plan.currency.code}, the account in {currency.code}"
  else if seats = 0 then .error "a subscription needs at least one seat"
  else
    let trial := plan.trialDays > 0
    let anchorDay := (Date.ofDays day).day
    let period := if trial then { start := day, stop := day + plan.trialDays }
      else periodFrom plan.interval anchorDay day
    let a : Account := {
      id, currency, tax, credit := 0, invoices := [], nextNumber := 1, today := day,
      sub := { plan, seats, period, anchorDay, status := if trial then .trialing else .active } }
    if trial then .ok (a, [.notify s!"Your {plan.trialDays}-day trial of {plan.name} has started."])
    else
      .ok (a.issue [{ kind := .period, amount := plan.price seats,
                      description := s!"{seatsText plan seats}, {period.describe}" }] true)

/-- Start every period that has ended by `today` (bounded by `fuel`). -/
@[leanto, leanto_cost_lint "bounded by the fuel argument (periods elapsed); each step appends at most two actions"]
def Account.renew (a : Account) (acts : List Action) : Nat → Account × List Action
  | 0 => (a, acts)
  | fuel + 1 =>
    let s := a.sub
    if s.status == .canceled || a.today < s.period.stop then (a, acts)
    else if s.cancelAtPeriodEnd then
      ({ a with sub := { s with status := .canceled } },
       acts ++ [.notify s!"Your {s.plan.name} subscription has ended."])
    else
      -- the first paid period after a trial sets the billing day
      let anchorDay := if s.status == .trialing then (Date.ofDays s.period.stop).day else s.anchorDay
      let period := periodFrom s.plan.interval anchorDay s.period.stop
      let status := if s.status == .trialing then .active else s.status
      let a := { a with sub := { s with period, anchorDay, status } }
      let (a, out) := a.issue [{ kind := .period, amount := s.plan.price s.seats,
                                 description := s!"{seatsText s.plan s.seats}, {period.describe}" }] true
      Account.renew a (acts ++ out) fuel

/-- Charge again the newest open invoice, if a retry is due. -/
@[leanto] def Account.retry (a : Account) : Account × List Action :=
  match a.sub.retryOn with
  | some d =>
    if d ≤ a.today && a.sub.status == .pastDue then
      match (a.invoices.filter (·.status == .open)).getLast? with
      | some inv => ({ a with sub := { a.sub with retryOn := none } }, [.charge inv.number inv.amountDue])
      | none => ({ a with sub := { a.sub with retryOn := none } }, [])
    else (a, [])
  | none => (a, [])

/-- Move a subscription to `plan` with `seats` today: the prorated
difference, invoiced now (a credit if it is cheaper). -/
@[leanto] def Account.change (a : Account) (plan : Plan) (seats : Nat) : Except String (Account × List Action) :=
  let s := a.sub
  if s.status == .canceled then .error "the subscription is canceled"
  else if plan.currency != a.currency then
    .error s!"plan {plan.id} is priced in {plan.currency.code}, the account in {a.currency.code}"
  else if seats = 0 then .error "a subscription needs at least one seat"
  else if plan == s.plan && seats == s.seats then .ok (a, [])
  else if s.status == .trialing then
    .ok ({ a with sub := { s with plan, seats } }, [])
  else
    let old := s.plan.price s.seats
    let credit : Line := { kind := .prorationCredit, amount := -prorate old s.period a.today,
                           description := s!"Unused time on {seatsText s.plan s.seats}" }
    if plan.interval == s.plan.interval then
      let charge : Line := { kind := .prorationCharge, amount := prorate (plan.price seats) s.period a.today,
                             description := s!"Remaining time on {seatsText plan seats}" }
      .ok (({ a with sub := { s with plan, seats } }).issue [credit, charge] false)
    else
      -- a new interval starts a new period today
      let anchorDay := (Date.ofDays a.today).day
      let period := periodFrom plan.interval anchorDay a.today
      let charge : Line := { kind := .period, amount := plan.price seats,
                             description := s!"{seatsText plan seats}, {period.describe}" }
      .ok (({ a with sub := { s with plan, seats, period, anchorDay } }).issue [credit, charge] false)

/-- Replace invoice `n`. -/
@[leanto] def Account.setInvoice (a : Account) (n : Nat) (f : Invoice → Invoice) : Account :=
  { a with invoices := a.invoices.map fun i => if i.number == n then f i else i }

@[leanto] def Account.findInvoice (a : Account) (n : Nat) : Except String Invoice :=
  match a.invoices.find? (·.number == n) with
  | some i => .ok i
  | none => .error s!"no invoice {n}"

@[leanto] def step (a : Account) (e : Event) : Except String (Account × List Action) :=
  match e with
  | .advance day =>
    if day < a.today then .error "time does not go backwards"
    else
      let a := { a with today := day }
      -- at most one renewal per day passed (and one more)
      let (a, out) := a.renew [] (day - a.sub.period.start + 1)
      let (a, retries) := a.retry
      .ok (a, out ++ retries)
  | .changePlan plan => a.change plan a.sub.seats
  | .changeSeats seats => a.change a.sub.plan seats
  | .change plan seats => a.change plan seats
  | .applyCoupon c =>
    if a.sub.status == .canceled then .error "the subscription is canceled"
    else
      let cycles := match c.duration with
        | .once => 1
        | .repeating n => n
        | .forever => 0
      if cycles = 0 && c.duration != .forever then .error s!"coupon {c.code} applies to no invoices"
      else .ok ({ a with sub := { a.sub with coupon := some c, couponCycles := cycles } }, [])
  | .cancel atPeriodEnd =>
    if a.sub.status == .canceled then .error "the subscription is already canceled"
    else if atPeriodEnd then
      .ok ({ a with sub := { a.sub with cancelAtPeriodEnd := true } },
           [.notify s!"Your subscription will end on {(Date.ofDays a.sub.period.stop).toString}."])
    else
      .ok ({ a with sub := { a.sub with status := .canceled, retryOn := none } },
           [.notify "Your subscription has been canceled."])
  | .resume =>
    if a.sub.status == .canceled then .error "the subscription is canceled"
    else .ok ({ a with sub := { a.sub with cancelAtPeriodEnd := false } }, [])
  | .paymentSucceeded n => do
    let inv ← a.findInvoice n
    if inv.status != .open then throw s!"invoice {n} is not open"
    -- only an open invoice is paid (whatever else shares its number)
    let a := a.setInvoice n fun i => if i.status == .open then { i with status := .paid, amountPaid := i.amountDue } else i
    let status := if a.sub.status == .pastDue then .active else a.sub.status
    return ({ a with sub := { a.sub with status, failedAttempts := 0, retryOn := none } }, [])
  | .paymentFailed n => do
    let inv ← a.findInvoice n
    if inv.status != .open then throw s!"invoice {n} is not open"
    let attempts := a.sub.failedAttempts + 1
    if attempts ≥ maxAttempts then
      let a := a.setInvoice n fun i => if i.status == .open then { i with status := .void } else i
      return ({ a with sub := { a.sub with status := .canceled, failedAttempts := attempts, retryOn := none } },
              [.notify s!"We could not collect invoice {n} after {attempts} attempts; your subscription has been canceled."])
    else
      let delay := retryDelays.getD (attempts - 1) 7
      let status := if a.sub.status == .canceled then .canceled else .pastDue
      return ({ a with sub := { a.sub with status, failedAttempts := attempts, retryOn := some (a.today + delay) } },
              [.notify s!"Payment for invoice {n} failed; we will retry on {(Date.ofDays (a.today + delay)).toString}."])
  | .refund n amount => do
    let inv ← a.findInvoice n
    let inv ← refund inv amount
    return (a.setInvoice n fun _ => inv, [])

end Billing
