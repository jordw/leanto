import Billing

/-!
# What billing promises

The statements a reviewer reads instead of the code. Proofs are in
`Proofs/`; `leanto check Specs Proofs` pairs them up.

Assumptions: amounts are cents; dates are from 1970 on; the host reports
every charge's outcome with `paymentSucceeded` or `paymentFailed`.
-/

namespace Billing.Spec

/-! ## Rounding -/

/-- Rounding is to the nearest cent: off by at most half. -/
def roundsToNearest : Prop :=
  ∀ (n : Int) (d : Nat), 0 < d → 2 * (d * divRound n d - n).natAbs ≤ d

/-- Rounding is symmetric: a credit rounds exactly like the charge it
reverses. -/
def roundingSymmetric : Prop :=
  ∀ (n : Int) (d : Nat), divRound (-n) d = -divRound n d

/-! ## Invoices -/

/-- An invoice adds up: its subtotal is the sum of its lines, and its total
is the subtotal less the discount plus any tax charged on top. -/
def invoiceAddsUp : Prop :=
  ∀ number day currency lines coupon (tax : TaxRate) credit,
    let inv := (buildInvoice number day currency lines coupon tax credit).1
    inv.subtotal = sumAmounts (lines.map (·.amount)) ∧
    inv.total = inv.subtotal - inv.discount + (if tax.mode = .exclusive then inv.tax else 0)

/-- What is charged is the total less the credit used, and never more than
the total. -/
def amountDueExact : Prop :=
  ∀ number day currency lines coupon tax credit,
    let inv := (buildInvoice number day currency lines coupon tax credit).1
    inv.amountDue + inv.creditApplied = inv.total.toNat

/-- Account credit is conserved: what an invoice uses comes out of it, and a
negative total (a downgrade) goes into it. -/
def creditConserved : Prop :=
  ∀ number day currency lines coupon tax credit,
    let (inv, credit') := buildInvoice number day currency lines coupon tax credit
    credit' + inv.creditApplied = credit + (-inv.total).toNat

/-- A coupon never takes off more than the subtotal, and nothing from a
credit. -/
def discountBounded : Prop :=
  ∀ (k : DiscountKind) (subtotal : Int),
    0 ≤ discountOf k subtotal ∧ discountOf k subtotal ≤ max subtotal 0

/-! ## Proration -/

/-- Part of a period never costs more than the whole period. -/
def prorationBounded : Prop :=
  ∀ (amount : Nat) (p : Period) (day : Nat), 0 ≤ prorate amount p day ∧ prorate amount p day ≤ amount

/-- Switching plans and straight back on the same day costs nothing: the
two invoices' totals cancel out. -/
def noProfitFromSwitchingBack : Prop :=
  ∀ (a : Account) (plan : Plan) a1 acts1 a2 acts2,
    a.sub.status = .active → plan.interval = a.sub.plan.interval →
    step a (.changePlan plan) = .ok (a1, acts1) →
    step a1 (.changePlan a.sub.plan) = .ok (a2, acts2) →
    sumAmounts ((a2.invoices.drop a.invoices.length).map (·.total)) = 0

/-! ## Refunds and dunning -/

/-- Invoices never refund more than was paid, and only paid invoices are
refunded at all: true of every account `step` produces. -/
def RefundsOk (a : Account) : Prop :=
  ∀ inv ∈ a.invoices, inv.refunded ≤ inv.amountPaid ∧ (inv.status ≠ .paid → inv.refunded = 0)

def refundsNeverExceedPayments : Prop :=
  ∀ (a : Account) (e : Event) a' acts, RefundsOk a → step a e = .ok (a', acts) → RefundsOk a'

/-- Dunning ends: a subscription that is not canceled has had fewer failed
payments in a row than cancel it. True of every account `step` produces. -/
def DunningOk (a : Account) : Prop :=
  a.sub.status ≠ .canceled → a.sub.failedAttempts < maxAttempts

def dunningEnds : Prop :=
  ∀ (a : Account) (e : Event) a' acts, DunningOk a → step a e = .ok (a', acts) → DunningOk a'

/-! ## Dates -/

/-- Day numbers and calendar dates convert back and forth exactly. (Tested,
not proved: the proof needs the year-of-era estimate in `Date.ofDays` never to
overshoot, a fact about nested divisions over a 146,097-day cycle that
`omega` cannot close and is too large for `decide`. `vectors/Dates.lean`
checks every day from 1970 to 2399, more than a full 400-year cycle.) -/
@[leanto_unproved] def daysRoundTrip : Prop :=
  ∀ n : Nat, (Date.ofDays n).toDays = n ∧ (Date.ofDays n).valid = true

end Billing.Spec
