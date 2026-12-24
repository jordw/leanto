/-!
# The number that a literal's decimal digits write

Only digits: Lean's `String.toNat?` takes `1_000` too, which a language's own function for it may not.
-/
namespace Leanto.Verification

/-- The number that decimal digits write. -/
def decimal (ds : List Char) : Option Nat := if ds ≠ [] ∧ ds.all Char.isDigit then some (Nat.ofDigitChars 10 ds 0) else none
/-- … after a `-`, if there is one. -/
def signed : List Char → Option Int
  | '-' :: ds => (decimal ds).map fun n : Nat => -(n : Int)
  | ds => (decimal ds).map fun n : Nat => (n : Int)

theorem decimal_signed {ds : List Char} {n : Nat} (h : decimal ds = some n) : signed ds = some (n : Int) := by
  unfold signed; split
  · unfold decimal at h; split at h
    · rename_i h'; simp at h'
    · cases h
  · rw [h]; rfl
theorem decimal_repr (n : Nat) : decimal (Nat.repr n).toList = some n := by
  have e : (Nat.repr n).toList = Nat.toDigits 10 n := by simp [Nat.repr]
  have h0 : Nat.toDigits 10 n ≠ [] := by simp
  rw [e, decimal, ite_eq_left ⟨h0, List.all_eq_true.2 fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc⟩, Nat.ofDigitChars_ten_toDigits]
theorem signed_repr (i : Int) : signed (toString i).toList = some i := by
  cases i with
  | ofNat n =>
    rw [show toString (Int.ofNat n) = Nat.repr n from rfl]
    have h := decimal_repr n
    unfold signed; split
    · rename_i ds e; rw [e, decimal] at h; split at h
      · rename_i h'; simp at h'
      · cases h
    · rw [h]; rfl
  | negSucc n =>
    rw [show toString (Int.negSucc n) = "-" ++ Nat.repr (n + 1) from rfl, String.toList_append, show "-".toList = ['-'] by simp, List.singleton_append]
    simp only [signed, decimal_repr]; rfl

end Leanto.Verification
