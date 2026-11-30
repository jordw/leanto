import Billing.Plan

/-!
# Discounts, tax and invoices

An invoice is built from its lines in one direction only:

    lines → subtotal → − discount → taxable → + tax → total
          → − account credit applied → amount due

* A coupon takes a percentage (in basis points) or a fixed amount off the
  subtotal, never more than the subtotal and never from a credit.
* Tax is a rate for the account's region on the discounted subtotal.
  Exclusive tax is added on top; inclusive tax is already in the prices
  and only shown (the part of the total that is tax).
* A negative total (a downgrade's credit) is owed nothing and goes to the
  account's credit; a positive total takes what credit there is first.
-/

namespace Billing

@[leanto] inductive DiscountKind
  /-- Basis points off (`2500` = 25%). -/
  | percent (bps : Nat)
  /-- Cents off. -/
  | amount (cents : Nat)
  deriving BEq, Repr, Inhabited

@[leanto] inductive CouponDuration
  | once
  | repeating (cycles : Nat)
  | forever
  deriving BEq, Repr, Inhabited

@[leanto] structure Coupon where
  code : String
  kind : DiscountKind
  duration : CouponDuration
  deriving BEq, Repr, Inhabited

/-- What a coupon takes off a subtotal: nothing from a credit, and never more
than the subtotal. -/
@[leanto] def discountOf (k : DiscountKind) (subtotal : Int) : Int :=
  if subtotal ≤ 0 then 0 else
  match k with
  | .percent bps => min subtotal (percentOf subtotal (min bps 10000))
  | .amount cents => min subtotal cents

@[leanto] inductive TaxMode
  | exclusive | inclusive
  deriving BEq, DecidableEq, Repr, Inhabited

@[leanto] structure TaxRate where
  region : String
  /-- Basis points (`825` = 8.25%). -/
  bps : Nat
  mode : TaxMode
  deriving BEq, Repr, Inhabited

/-- The tax in `taxable` cents: added on top (exclusive) or the part of it
that is tax (inclusive). Negative for a credit. -/
@[leanto] def taxOf (r : TaxRate) (taxable : Int) : Int :=
  match r.mode with
  | .exclusive => percentOf taxable r.bps
  | .inclusive => taxable - divRound (taxable * 10000) (10000 + r.bps)

@[leanto] inductive LineKind
  /-- A full period at the current plan. -/
  | period
  /-- The rest of a period at a new plan or seat count. -/
  | prorationCharge
  /-- The unused rest of a period at the old plan or seat count. -/
  | prorationCredit
  deriving BEq, DecidableEq, Repr, Inhabited

@[leanto] structure Line where
  kind : LineKind
  description : String
  amount : Int
  deriving BEq, Repr, Inhabited

@[leanto] inductive InvoiceStatus
  | open | paid | void
  deriving BEq, DecidableEq, Repr, Inhabited

@[leanto] def InvoiceStatus.name : InvoiceStatus → String
  | .open => "open"
  | .paid => "paid"
  | .void => "void"

@[leanto] def LineKind.name : LineKind → String
  | .period => "period"
  | .prorationCharge => "prorationCharge"
  | .prorationCredit => "prorationCredit"

@[leanto] structure Invoice where
  number : Nat
  day : Nat
  currency : Currency
  lines : List Line
  subtotal : Int
  discount : Int
  tax : Int
  taxMode : TaxMode
  total : Int
  creditApplied : Nat
  amountDue : Nat
  status : InvoiceStatus
  amountPaid : Nat := 0
  refunded : Nat := 0
  deriving BEq, Repr, Inhabited

/-- What an optional coupon takes off `subtotal`. -/
@[leanto] def couponDiscount (coupon : Option Coupon) (subtotal : Int) : Int :=
  match coupon with
  | some c => discountOf c.kind subtotal
  | none => 0

/-- The total of `taxable` cents with `t` tax: exclusive tax is added. -/
@[leanto] def withTax (mode : TaxMode) (taxable t : Int) : Int :=
  match mode with
  | .exclusive => taxable + t
  | .inclusive => taxable

/-- The invoice for `lines`, and the account credit left afterwards. -/
@[leanto] def buildInvoice (number day : Nat) (currency : Currency) (lines : List Line)
    (coupon : Option Coupon) (tax : TaxRate) (credit : Nat) : Invoice × Nat :=
  let subtotal := sumAmounts (lines.map (·.amount))
  let discount := couponDiscount coupon subtotal
  let taxable := subtotal - discount
  let t := taxOf tax taxable
  let total := withTax tax.mode taxable t
  let creditApplied := if total > 0 then min credit total.toNat else 0
  let amountDue := total.toNat - creditApplied
  let credit' := credit - creditApplied + (-total).toNat
  let inv : Invoice := {
    number, day, currency, lines, subtotal, discount, tax := t, taxMode := tax.mode, total,
    creditApplied, amountDue, status := if amountDue = 0 then .paid else .open }
  (inv, credit')

/-! ## Refunds -/

/-- Refund `amount` cents of a paid invoice: never more, in all, than was paid. -/
@[leanto] def refund (inv : Invoice) (amount : Nat) : Except String Invoice :=
  if inv.status != .paid then .error s!"invoice {inv.number} is not paid"
  else if amount = 0 then .error "a refund must be at least one cent"
  else if inv.refunded + amount > inv.amountPaid then
    .error s!"invoice {inv.number}: refunding {formatMoney inv.currency amount} would exceed the {formatMoney inv.currency (inv.amountPaid - inv.refunded : Nat)} left to refund"
  else .ok { inv with refunded := inv.refunded + amount }

end Billing
