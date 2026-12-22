import Leanto
/-! # Splitting a bill, to the cent -/
namespace Examples.SplitBill

/-- Split `cents` between `people`. Each pays an equal part of what is left, so no cent is lost. -/
@[leanto] def split (cents people : Nat) : List Nat :=
  match people with
  | 0 => []
  | others + 1 =>
    let share := cents / people
    share :: split (cents - share) others

/-- The shares always add up to the bill. -/
theorem split_sum (cents others : Nat) :
    (split cents (others + 1)).sum = cents := by
  induction others generalizing cents with
  | zero => simp [split]
  | succ n ih =>
    rw [split, List.sum_cons, ih]
    exact Nat.add_sub_cancel' (Nat.div_le_self ..)

end Examples.SplitBill
