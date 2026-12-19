import Examples.Money

/-!
# Proposed spec: money arithmetic (rounding, percentages, splitting, ledger)

`Specs/Money.lean` covers `format` and `parse`. This file covers what a
billing app settles with them: rounding to a cent, currency conversion,
percentages, splitting a charge, and the ledger. Proved in
`Proofs/MoneyArith.lean`. Proposed, not adopted: `Specs/` is human-owned.
No assumptions beyond those in each statement: every `Int`.
-/

namespace Examples.Money.Spec
open Examples.Money

/-- `roundDiv n d` is the integer nearest to `n / d` (no integer is closer, so the error is
at most half a unit), and a tie goes away from zero (`1.5 ↦ 2`, `-1.5 ↦ -2`). Not banker's
rounding. For `d = 0` the answer is `0`. -/
def roundDivNearest : Prop := ∀ (n : Int) (d : Nat),
  (d = 0 → roundDiv n d = 0) ∧
  (0 < d → (∀ k : Int, (n - roundDiv n d * d).natAbs ≤ (n - k * d).natAbs) ∧
    (2 * (n - roundDiv n d * d).natAbs = d → n.natAbs < (roundDiv n d).natAbs * d))

/-- Rounding does not favour a sign: `roundDiv (-n) d = -roundDiv n d`. A refund of a charge
is exactly the negative of the charge. -/
def roundDivOdd : Prop := ∀ (n : Int) (d : Nat), roundDiv (-n) d = -roundDiv n d

/-- Rounding never reorders amounts: a bigger numerator never gives a smaller result. -/
def roundDivMonotone : Prop := ∀ (n m : Int) (d : Nat), n ≤ m → roundDiv n d ≤ roundDiv m d

/-- A conversion is within half a cent of the exact amount: `|10000 * result - amount * rate|`
is at most `5000` (the rate is in ten-thousandths). -/
def convertWithinHalfCent : Prop := ∀ amount rate : Int,
  (10000 * convertCents amount rate - amount * rate).natAbs ≤ 5000

/-- A percentage is within half a cent of the exact share (`pct` in hundredths of a percent). -/
def percentWithinHalfCent : Prop := ∀ amount pct : Int,
  (10000 * percentOf amount pct - amount * pct).natAbs ≤ 5000

/-- Rate `1` (`10000`) and `100%` (`10000`) change nothing; rate `0` gives `0`. -/
def identityRates : Prop := ∀ amount : Int,
  convertCents amount 10000 = amount ∧ percentOf amount 10000 = amount ∧
  convertCents amount 0 = 0 ∧ percentOf amount 0 = 0

/-- With a non-negative rate, a larger amount never converts to a smaller one. -/
def convertMonotone : Prop := ∀ a b r : Int, 0 ≤ r → a ≤ b → convertCents a r ≤ convertCents b r

/-- Of a non-negative amount, a larger percentage is never a smaller share. -/
def percentMonotone : Prop := ∀ a p q : Int, 0 ≤ a → p ≤ q → percentOf a p ≤ percentOf a q

/-- Splitting a charge into `n > 0` parts loses and invents nothing: `n - 1` charges of
`splitCharge` and a last one of `splitCharge + chargeRemainder` add up to `amount`. -/
def splitConserves : Prop := ∀ (amount n : Int), 0 < n →
  ledgerBalance (List.replicate (n.toNat - 1) (splitCharge amount n) ++
    [splitCharge amount n + chargeRemainder amount n]) = amount

/-- The remainder of a split is smaller than the divisor and never has the opposite sign of the
amount (so the last charge is never more than `n - 1` cents off, and never flips sign). -/
def remainderBounded : Prop := ∀ amount n : Int, n ≠ 0 →
  (chargeRemainder amount n).natAbs < n.natAbs ∧ 0 ≤ chargeRemainder amount n * amount

/-- A ledger's balance does not depend on the order of its charges, and adding charges adds
balances. -/
def ledgerOrderFree : Prop := ∀ l₁ l₂ : List Int,
  ledgerBalance (l₁ ++ l₂) = ledgerBalance l₁ + ledgerBalance l₂ ∧
  (l₁.Perm l₂ → ledgerBalance l₁ = ledgerBalance l₂)

end Examples.Money.Spec
