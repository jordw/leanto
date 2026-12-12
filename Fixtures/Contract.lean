import Leanto

/-! Contracted exports (proposals/rpc-interface.md): the functions, specs and
proofs `leanto contract Fixtures.Contract --proofs Fixtures.Contract` pairs.
The fixture states its own specs (`Specs/` is human-owned, and these are test
inputs, not part of leanto's promise). The expected contract JSON, and the
doc block in each language, are snapshotted in `tests/contract/`.

* `double`: a proved spec, and a spec that mentions it through a helper predicate
* `clamp`: a tested-only spec
* `untouched`: no spec at all
* `inc`, `dec`: one spec mentions both
* `viaHelper`: mentioned only by a helper predicate (`Spec.Small`), which a spec uses
* `succeeds`: appears only in a hypothesis (`succeeds x = y → …`), "assumes"
* `viaImplies`, `viaNot`: the same hypothesis written through a helper
  (`Implies (viaImplies n = m) …`) or a negation (`¬ (viaNot n = m ∧ m < 2)`):
  "assumes" too, never a result
* `lease`, `pickCell`, `Pos`, `Table`: Nat53 and refined parameters
* `wide`: a refined parameter whose type is longer than a line (Lean's printer
  wraps it; the block keeps it on one comment line)
-/

open Leanto

namespace Fixtures.Contract

/-- Twice `n`. -/
@[leanto] def double (n : Nat) : Nat := 2 * n

@[leanto] def clamp (n : Nat) : Nat := if n > 100 then 100 else n

@[leanto] def untouched (n : Nat) : Nat := n + 1

@[leanto] def inc (n : Nat) : Nat := n + 1

@[leanto] def dec (n : Nat) : Nat := n - 1

@[leanto] def viaHelper (n : Nat) : Nat := n + 7

@[leanto] def succeeds (n : Nat) : Nat := n + 2

@[leanto] def viaImplies (n : Nat) : Nat := n + 2

@[leanto] def viaNot (n : Nat) : Nat := n + 2

/-- A Nat53 argument, and the same as a Nat that is not range-checked. -/
@[leanto] def lease (ms : Nat53) (_spare : Nat53) : Nat53 := ms

@[leanto] def leasePlain (ms : Nat) : Nat := ms

/-- A `Fin` parameter and a proof field. -/
@[leanto] structure Pos where
  n : Nat
  pos : n > 0

@[leanto] def pickCell (xs : Vector Nat 3) (i : Fin 3) : Nat := xs[i]

@[leanto] def posValue (p : Pos) : Nat := p.n

@[leanto] def wide (cells : List (Fin 4294967296 × Fin 4294967296 × Fin 4294967296 × Fin 4294967296 ×
    Fin 4294967296 × Fin 4294967296 × Fin 4294967296 × Fin 4294967296)) : Nat := cells.length

namespace Spec

/-- `double` doubles: proved. -/
def doubleDoubles : Prop := ∀ n, double n = n + n

/-- A helper predicate. -/
def Small (n : Nat) : Prop := viaHelper n ≤ n + 7

/-- Stated with a helper: proved. -/
def smallWhenAdded : Prop := ∀ n, Small n

/-- `clamp` never exceeds 100: checked by tests only
(`tests/vectors` replay `clamp` on edge values). -/
@[leanto_unproved] def clampBounded : Prop := ∀ n, clamp n ≤ 100

/-- One spec, two functions. -/
def incDec : Prop := ∀ n, dec (inc n) = n

/-- `succeeds` is only a hypothesis here: the spec says nothing of it. -/
def underSucceeds : Prop := ∀ n m, succeeds n = m → 2 ≤ m

/-- Implication as a helper: its first argument is a hypothesis. -/
def Implies (a b : Prop) : Prop := a → b

/-- `underSucceeds` through `Implies`: still only a hypothesis. -/
def underImplies : Prop := ∀ n m, Implies (viaImplies n = m) (2 ≤ m)

/-- `underSucceeds` as a negation: still only a hypothesis. -/
def underNot : Prop := ∀ n m, ¬ (viaNot n = m ∧ m < 2)

end Spec

theorem doubleDoubles : Spec.doubleDoubles := by
  intro n; simp [double]; omega

theorem smallWhenAdded : Spec.smallWhenAdded := by
  intro n; simp [Spec.Small, viaHelper]

theorem incDec : Spec.incDec := by
  intro n; simp [inc, dec]

theorem underSucceeds : Spec.underSucceeds := by
  intro n m h; simp [succeeds] at h; omega

theorem underImplies : Spec.underImplies := by
  intro n m h; simp [viaImplies] at h; omega

theorem underNot : Spec.underNot := by
  intro n m ⟨h, hm⟩; simp [viaNot] at h; omega

end Fixtures.Contract
