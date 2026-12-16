/-! Probe (2026-12-16, docs/provable-subset.md): a counting `while` loop is provably equal to a
terminating recursive function on Lean 4.36, through `Lean.Loop.forIn_eq_of_monadTail` and
induction on the measure; `#print axioms countW_eq`: propext, Classical.choice, Quot.sound.
Run: `cp docs/spikes/provable-subset/WhileLoop.lean dev/ && bin/dev --dev lake env lean WhileLoop.lean`. -/
import Init.Internal.Order.While
def countW (n : Nat) : Nat := Id.run do
  let mut i := 0
  let mut s := 0
  while i < n do
    s := s + i
    i := i + 1
  return s

def countR (n i s : Nat) : Nat :=
  if i < n then countR n (i + 1) (s + i) else s
termination_by n - i

theorem loop_eq (n i s : Nat) :
    (Lean.Loop.forIn (m := Id) Lean.Loop.mk ((i, s) : Nat × Nat) fun _ r =>
      if r.1 < n then pure (ForInStep.yield (r.1 + 1, r.2 + r.1)) else pure (ForInStep.done (r.1, r.2))).2
    = countR n i s := by
  induction h : n - i generalizing i s with
  | zero =>
    rw [Lean.Loop.forIn_eq_of_monadTail]
    have : ¬ i < n := by omega
    simp [this]; unfold countR; simp [this]; rfl
  | succ k ih =>
    rw [Lean.Loop.forIn_eq_of_monadTail]
    have hi : i < n := by omega
    simp [hi]
    rw [ih (i+1) (s+i) (by omega)]
    conv => rhs; rw [countR]
    simp [hi]

theorem countW_eq (n : Nat) : countW n = countR n 0 0 := by
  rw [← loop_eq]; unfold countW; simp only [Id.run, bind_pure_comp]; rfl
#print axioms countW_eq
