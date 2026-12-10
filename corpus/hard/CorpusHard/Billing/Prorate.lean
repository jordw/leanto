import Leanto

/-! # Billing: proration of a subscription (hard corpus, program 1)

A subscription is billed monthly in advance. When a customer changes plan,
or cancels, part-way through a billing month, the unused part of the old
charge is credited and the used part of the new charge is billed, each
prorated by days. Three business rules decide the amounts:

* **Rounding.** A product names its rounding rule in its configuration, as a
  string: `"half-up"` (the usual invoice rule: x.5 goes up), `"half-even"`
  (banker's rounding), `"floor"` (a credit never exceeds what was paid) or
  `"ceil"` (a charge never falls below its cost). Any other name is refused.
* **Segments.** A price change inside a cycle splits it into segments. Each
  segment is prorated and rounded on its own, so the total can differ from
  rounding the whole cycle once. Invoices show per-segment lines.
* **Minimum charge.** A charge that is positive but below the product's
  minimum is raised to the minimum, unless the credit covers it.

Money is in cents (`Nat`). A switch between plans can be a credit, so its
delta is an `Int`. Dates are a year, a month and a day of that month; the
month's length follows the Gregorian leap-year rule.

Every entry point is `@[leanto]`. Helpers are not exported. The vector file
(`corpus/hard/vectors/Prorate.lean`) computes all expected values with Lean.
-/

namespace Prorate

/-! ## Rounding -/

/-- The rounding rules a product can name. -/
inductive Rounding where
  | halfUp
  | halfEven
  | floor
  | ceil
  deriving DecidableEq, Repr

/-- The rule a configuration name stands for, if there is one. -/
def Rounding.ofName : String → Option Rounding
  | "half-up" => some .halfUp
  | "half-even" => some .halfEven
  | "floor" => some .floor
  | "ceil" => some .ceil
  | _ => none

/-- `n / d` rounded by the rule `r`. Requires `d > 0` (callers check it). -/
def divRound (r : Rounding) (n d : Nat) : Nat :=
  let q := n / d
  let rest := n % d
  match r with
  | .floor => q
  | .ceil => if rest == 0 then q else q + 1
  | .halfUp => if 2 * rest >= d then q + 1 else q
  | .halfEven =>
    if 2 * rest > d then q + 1
    else if 2 * rest < d then q
    else if q % 2 == 1 then q + 1
    else q

/-- The charge for `days` of a `cycleDays`-day cycle at `cents` a cycle,
rounded once. -/
def prorateCents (r : Rounding) (cents days cycleDays : Nat) : Nat :=
  divRound r (cents * days) cycleDays

/-! ## Calendar -/

/-- The Gregorian leap-year rule. -/
def isLeap (year : Nat) : Bool :=
  (year % 4 == 0 && year % 100 != 0) || year % 400 == 0

/-- The number of days in a month, or `none` for a month that does not exist. -/
@[leanto] def daysInMonth (year month : Nat) : Option Nat :=
  if month == 0 || month > 12 then none
  else some (match month with
    | 2 => if isLeap year then 29 else 28
    | 4 | 6 | 9 | 11 => 30
    | _ => 31)

/-- The days of the month still unused after `day` (the day of the change
counts as used). `none` if the day is not in the month. -/
@[leanto] def unusedDays (year month day : Nat) : Option Nat := do
  let dim ← daysInMonth year month
  if day == 0 || day > dim then none
  else pure (dim - day)

/-! ## Plans and their prices -/

/-- A plan in the catalogue. -/
structure Plan where
  name : String
  monthlyCents : Nat
  deriving Repr

/-- The catalogue. Prices are the list prices, before any discount. -/
def catalogue : List Plan := [
  { name := "basic", monthlyCents := 900 },
  { name := "plus", monthlyCents := 2400 },
  { name := "team", monthlyCents := 4900 },
  { name := "enterprise", monthlyCents := 19900 },
  { name := "free", monthlyCents := 0 }
]

/-- A plan's monthly price, if the catalogue has the plan. -/
@[leanto] def planPrice (name : String) : Option Nat :=
  (catalogue.find? (fun p => p.name == name)).map (·.monthlyCents)

/-! ## Prorating -/

/-- The charge for `days` of a cycle, under a rule named in configuration.
`none` if the rule is unknown, the cycle is empty, or `days` is longer than
the cycle. -/
@[leanto] def prorated (cents days cycleDays : Nat) (rule : String) : Option Nat :=
  match Rounding.ofName rule with
  | none => none
  | some r =>
    if cycleDays == 0 || days > cycleDays then none
    else some (prorateCents r cents days cycleDays)

/-- Signed cents for switching from `oldCents` to `newCents` with `daysLeft`
days of a `cycleDays`-day cycle left: the unused old price is credited and
the new price is charged for the same days. Negative means a credit. -/
@[leanto] def switchDelta (oldCents newCents daysLeft cycleDays : Nat) (rule : String) : Option Int :=
  match Rounding.ofName rule with
  | none => none
  | some r =>
    if cycleDays == 0 || daysLeft > cycleDays then none
    else
      let charge : Int := prorateCents r newCents daysLeft cycleDays
      let credit : Int := prorateCents r oldCents daysLeft cycleDays
      some (charge - credit)

/-- A change of cycle price: from day `day` (0-based, from the cycle's start)
the cycle costs `cents` a cycle. -/
structure Change where
  day : Nat
  cents : Nat
  deriving Repr

/-- The segments of a cycle: (days, cycle price) pairs, from the start price
`start` and the changes, which must be in day order and before the cycle's
end. A change on the same day as the previous one replaces its price, so a
zero-day segment never appears. -/
def segments (start cycleDays : Nat) (changes : List Change) : List (Nat × Nat) :=
  go start 0 changes
where
  go (cur pos : Nat) : List Change → List (Nat × Nat)
    | [] => [(cycleDays - pos, cur)]
    | c :: cs =>
      if c.day ≤ pos then go c.cents pos cs
      else (c.day - pos, cur) :: go c.cents c.day cs

/-- Whether a list of days is in non-decreasing order. -/
def ascending : List Nat → Bool
  | a :: b :: rest => a ≤ b && ascending (b :: rest)
  | _ => true

/-- The charge for a whole cycle that starts at `start` and changes price at
the given (day, cents) points, each segment rounded on its own. `none` if the
rule is unknown, the cycle is empty, the days are out of order, or a change
falls outside the cycle. -/
@[leanto] def cycleCharge (start cycleDays : Nat) (changes : List (Nat × Nat)) (rule : String) : Option Nat :=
  match Rounding.ofName rule with
  | none => none
  | some r =>
    let days := changes.map (fun p => p.1)
    if cycleDays == 0 || !ascending days || days.any (fun d => d ≥ cycleDays) then none
    else
      let cs := changes.map (fun p => ({ day := p.1, cents := p.2 } : Change))
      some ((segments start cycleDays cs).foldl
        (fun acc seg => acc + prorateCents r seg.2 seg.1 cycleDays) 0)

/-! ## Credits and the minimum charge -/

/-- Applies a credit to a charge. The credit covers as much of the charge as
it can; what is still owed is raised to `minCents` if it is positive and
below it. Returns what is payable and the credit left over. -/
@[leanto] def payable (charge credit minCents : Nat) : Nat × Nat :=
  let applied := min charge credit
  let due := charge - applied
  let left := credit - applied
  if due > 0 && due < minCents then (minCents, left) else (due, left)

/-! ## Entry points that combine the above -/

/-- What a cancellation on `day` of a month is worth, as a signed amount:
the unused part of the plan's monthly price, credited (negative) or, when
the rule rounds it, reported as the credit that is given back. -/
@[leanto] def cancelQuote (cents year month day : Nat) (rule : String) : Option Int := do
  let dim ← daysInMonth year month
  let unused ← unusedDays year month day
  switchDelta cents 0 unused dim rule

/-- The change between two catalogue plans on a given day of a month. -/
@[leanto] def planChange (fromName toName : String) (year month day : Nat) (rule : String) : Option Int := do
  let oldCents ← planPrice fromName
  let newCents ← planPrice toName
  let dim ← daysInMonth year month
  let unused ← unusedDays year month day
  switchDelta oldCents newCents unused dim rule

/-- A plan change's payable amount: the new plan's charge for the unused days
is paid after the old plan's credit, with the product's minimum. -/
@[leanto] def changePayable (fromName toName : String) (year month day : Nat) (rule : String) (minCents : Nat) : Option (Nat × Nat) := do
  let oldCents ← planPrice fromName
  let newCents ← planPrice toName
  let dim ← daysInMonth year month
  let unused ← unusedDays year month day
  let charge ← prorated newCents unused dim rule
  let credit ← prorated oldCents unused dim rule
  pure (payable charge credit minCents)

/-- The monthly total of a list of plan names, each priced at its catalogue
price, and rejected if any name is unknown. Used for a seat bundle. -/
@[leanto] def bundleTotal (names : List String) : Option Nat :=
  names.foldl (fun acc n => do
    let total ← acc
    let p ← planPrice n
    pure (total + p)) (some 0)

end Prorate
