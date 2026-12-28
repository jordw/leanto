import Leanto
/-! Specs that say what a function never gives (tests/genout/never-specs.sh), of a workflow, and that workflow as a machine: what a state has
to have for that comes with `Step`. -/
namespace Fixtures.NeverSpecs
open Leanto

@[leanto] inductive Ask where | charge (cents : Nat) | ship
  deriving Repr, DecidableEq, Hashable
@[leanto] inductive End where | shipped | failed
  deriving Repr, DecidableEq, Hashable
@[leanto] structure Order where
  cents : Nat
  paid : Bool
  deriving Repr, DecidableEq, Hashable

@[leanto] def start (cents : Nat) : Step Order Ask End :=
  if cents = 0 then .done .failed else .await ⟨cents, false⟩ (.charge cents)
@[leanto] def resume (o : Order) (ok : Bool) : Step Order Ask End :=
  if o.paid then .done (if ok then .shipped else .failed) else if ok then .await { o with paid := true } .ship else .done .failed
@[leanto] def cents (o : Order) : Nat := o.cents

def asks (s : Step Order Ask End) (a : Ask) : Prop := match s with | .await _ b => b = a | .done _ => False

/-- It never asks for both at once. -/
def Spec.neverBoth : Prop := ∀ o ok n, ¬ (asks (resume o ok) (.charge n) ∧ asks (resume o ok) .ship)
/-- It never starts with the parcel. -/
def Spec.neverShipsFirst : Prop := ∀ n, ¬ asks (start n) .ship
/-- Only assumes `cents`: `¬ (p ∧ ¬ q)` is `p → q`. -/
def Spec.assumesCents : Prop := ∀ o, ¬ (cents o = 0 ∧ ¬ (o.cents = 0))
/-- Only assumes it too: this is `cents o = 7 → o.cents = 7`. -/
def Spec.assumesByOr : Prop := ∀ o, ¬ (cents o = 7 ∧ (o.cents ≠ 7 ∨ cents o = 8))
/-- True of any function. -/
def Spec.ofAny : Prop := ∀ o, ¬ (cents o = 1 ∧ ¬ (cents o = 1))

theorem neverBoth : Spec.neverBoth := by
  intro o ok n h; unfold asks at h; split at h
  · exact absurd (h.1.symm.trans h.2) (by simp)
  · exact h.1
theorem neverShipsFirst : Spec.neverShipsFirst := by
  intro n h; unfold start at h; split at h
  · exact h
  · exact absurd h (by simp [asks])
theorem assumesCents : Spec.assumesCents := by
  intro o h; exact h.2 h.1
theorem assumesByOr : Spec.assumesByOr := by
  intro o ⟨h, r⟩; rcases r with r | r
  · exact r h
  · rw [h] at r; cases r
theorem ofAny : Spec.ofAny := by
  intro o h; exact h.2 h.1

def machine : Machine (Step Order Ask End) Bool := Machine.ofWorkflow ⟨start, resume⟩ 5 [true, false]
example : LawfulBEq (Step Order Ask End) := inferInstance
example : Hashable (Step Order Ask End) := inferInstance

end Fixtures.NeverSpecs
