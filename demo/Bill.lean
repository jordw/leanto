import Examples.SplitBill

/-! README.md's bill: why "the shares add up" is not enough, and the theorem
that says the split is fair. demo/record checks the proofs. -/

namespace Demo.Bill
open Examples.SplitBill

/-- One person pays for everyone. -/
def onePays (cents others : Nat) : List Nat :=
  cents :: List.replicate others 0

/-- These shares add up to the bill too. -/
theorem onePays_sum (cents others : Nat) :
    (onePays cents others).sum = cents := by
  simp [onePays]

/-- If the bill is between `q` and `q + 1` cents a head, so is every share. -/
theorem split_near (q people cents : Nat) (lo : q * people ≤ cents)
    (hi : cents ≤ (q + 1) * people) : ∀ s ∈ split cents people, q ≤ s ∧ s ≤ q + 1 := by
  induction people generalizing cents with
  | zero => simp [split]
  | succ n ih =>
    have h1 : q ≤ cents / (n + 1) := (Nat.le_div_iff_mul_le n.succ_pos).2 lo
    have h2 : cents / (n + 1) ≤ q + 1 := by
      have := Nat.div_le_div_right (c := n + 1) hi
      rwa [Nat.mul_div_cancel _ n.succ_pos] at this
    have h3 : cents / (n + 1) * (n + 1) ≤ cents := Nat.div_mul_le_self ..
    have h4 : cents < (cents / (n + 1) + 1) * (n + 1) := by
      rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ cents n.succ_pos
    intro s hs
    rw [split, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨h1, h2⟩
    · rcases (by omega : cents / (n + 1) = q ∨ cents / (n + 1) = q + 1) with h | h <;>
        rw [h] at h3 h4 hs <;>
        refine ih _ ?_ ?_ s hs <;> simp only [Nat.add_mul, Nat.mul_add] at * <;> omega

/-- No two shares differ by more than a cent. -/
theorem split_even (cents people : Nat) :
    ∀ a ∈ split cents people, ∀ b ∈ split cents people, a ≤ b + 1
    := by
  intro a ha b hb
  have near := split_near (cents / people) people cents (Nat.div_mul_le_self ..)
  cases people with
  | zero => simp [split] at ha
  | succ n =>
    have hi := Nat.le_of_lt (Nat.lt_mul_div_succ cents n.succ_pos)
    rw [Nat.mul_comm] at hi
    have := near hi a ha
    have := near hi b hb
    omega

end Demo.Bill
