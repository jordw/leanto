import Billing.Money
import Billing.Calendar

/-!
# Plans and billing periods

A plan has a base price per interval and a price per seat beyond the seats
it includes. Prices are whole cents. A period is the half-open range of day
numbers `[start, stop)` one interval long.
-/

namespace Billing

@[leanto] inductive Interval
  | month | year
  deriving BEq, DecidableEq, Repr, Inhabited

@[leanto] structure Plan where
  id : String
  name : String
  currency : Currency
  interval : Interval
  /-- Cents per interval. -/
  basePrice : Nat
  /-- Cents per seat per interval, for seats beyond `includedSeats`. -/
  seatPrice : Nat
  includedSeats : Nat
  /-- Days free before the first invoice (on a new subscription only). -/
  trialDays : Nat
  deriving BEq, Repr, Inhabited

/-- The price of one full interval with `seats` seats. Fewer seats than are
included cost the base price. -/
@[leanto] def Plan.price (p : Plan) (seats : Nat) : Nat :=
  p.basePrice + p.seatPrice * (seats - p.includedSeats)

@[leanto] structure Period where
  start : Nat
  stop : Nat
  deriving BEq, Repr, Inhabited

@[leanto] def Period.length (p : Period) : Nat := p.stop - p.start

/-- The period of `interval` that begins on day `start`, for a subscription
billed on day `anchor` of the month: it ends on that day of the next month
(or year), or the month's last day if it is shorter. Keeping the anchor
rather than the previous period's end day means a subscription started on
Jan 31 renews on Feb 28, then Mar 31, not Mar 28 for ever after. -/
@[leanto] def periodFrom (interval : Interval) (anchor start : Nat) : Period :=
  let d := Date.ofDays start
  let months := match interval with
    | .month => 1
    | .year => 12
  let next := d.addMonths months
  { start, stop := { next with day := min anchor (daysInMonth next.year next.month) }.toDays }

/-- Days of `p` from `day` on (all of it before it starts, none after). -/
@[leanto] def Period.remaining (p : Period) (day : Nat) : Nat :=
  p.stop - max day p.start

/-! ## Proration

Changing plan or seats mid-period credits the unused part of what was paid
and charges the rest of the period at the new price, both by days:
`amount × remaining days / period days`, rounded. An upgrade is charged on
an invoice right away; a downgrade leaves a credit on the account for the
next invoice. -/

/-- `amount` for the part of `p` from `day` on. -/
@[leanto] def prorate (amount : Nat) (p : Period) (day : Nat) : Int :=
  divRound (amount * p.remaining day) p.length

end Billing
