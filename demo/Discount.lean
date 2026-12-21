import Lean

/- The site only displays outcomes for which we have a proof or a refutation.
   A rejected implementation has a concrete counterexample at a one-cent price. -/
abbrev Discount := Nat → Nat → Nat

def applyDiscount : Discount := fun price pct => price - price * pct / 100
def free : Discount := fun _ _ => 0
def unchanged : Discount := fun price _ => price

def bounded (f : Discount) : Prop := ∀ p pct, f p pct ≤ p
def zero (f : Discount) : Prop := ∀ p, f p 0 = p
def full (f : Discount) : Prop := ∀ p, f p 100 = 0

structure Review (f : Discount) where
  neverRaises : bounded f
  atZero : Decidable (zero f)
  atFull : Decidable (full f)

def outcomes {f : Discount} (r : Review f) : List Bool :=
  [@decide _ r.atZero, @decide _ r.atFull]

def percentReview : Review applyDiscount where
  neverRaises p _ := Nat.sub_le p _
  atZero := .isTrue (by intro p; simp [applyDiscount])
  atFull := .isTrue (by intro p; simp [applyDiscount])

def freeReview : Review free where
  neverRaises _ _ := Nat.zero_le _
  atZero := .isFalse (fun h => absurd (h 1) (by decide))
  atFull := .isTrue (fun _ => rfl)

def unchangedReview : Review unchanged where
  neverRaises _ _ := Nat.le_refl _
  atZero := .isTrue (fun _ => rfl)
  atFull := .isFalse (fun h => absurd (h 1) (by decide))

#eval IO.println (Lean.toJson [outcomes percentReview, outcomes freeReview, outcomes unchangedReview]).compress
