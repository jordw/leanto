import Leanto.Backend.Python.PyModel
/-!
# Lists and digits, for the proofs about rt.py (PyRtProof.lean)
-/
namespace Leanto.Backend.Python.Model.Runtime
open Leanto.Backend.Dyn Leanto.Backend.Python.Model

/-! ## Lists -/

theorem items_ofItems (r : List Val) : ∀ vs, items (ofItems vs (ofItems r)) = some (vs ++ r)
  | [] => by induction r with | nil => rfl | cons v r ih => show items (.tup [v, ofItems r]) = _; rw [items]; simpa [ofItems] using ih
  | v :: vs => by show items (.tup [v, ofItems vs (ofItems r)]) = _; rw [items, items_ofItems r vs]; rfl
theorem ofItems_of : ∀ {l : Val} {vs}, items l = some vs → l = ofItems vs := by
  intro l vs h
  fun_induction items l generalizing vs with
  | case1 => cases h; rfl
  | case2 h' t ih => obtain ⟨us, h1, rfl⟩ := Option.map_eq_some_iff.1 h; rw [ih h1]; rfl
  | case3 => cases h
theorem ofItems_append (vs us : List Val) (r : Val) : ofItems (vs ++ us) r = ofItems vs (ofItems us r) := by simp [ofItems]

/-! ## Numbers as text -/

/-- The last `k` digits of `b`. -/
def digits : Nat → Nat → List Char | 0, _ => [] | k + 1, b => digits k (b / 10) ++ [Nat.digitChar (b % 10)]
theorem digits_zero : ∀ k, digits k 0 = List.replicate k '0'
  | 0 => rfl
  | k + 1 => by rw [digits, Nat.zero_div, digits_zero k, List.replicate_succ']; rfl
theorem toDigits_split {a : Nat} (ha : 0 < a) : ∀ (k b : Nat), b < 10 ^ k → Nat.toDigits 10 (a * 10 ^ k + b) = Nat.toDigits 10 a ++ digits k b
  | 0, b, h => by have : b = 0 := by simpa using h
                  subst this; simp [digits]
  | k + 1, b, h => by
    have e : a * 10 ^ (k + 1) + b = 10 * (a * 10 ^ k + b / 10) + b % 10 := by rw [Nat.pow_succ]; have := Nat.div_add_mod b 10; rw [Nat.mul_add, Nat.add_assoc, this, ← Nat.mul_assoc a, Nat.mul_comm 10 (a * _)]
    have hp : 0 < a * 10 ^ k + b / 10 := Nat.lt_of_lt_of_le (Nat.mul_pos ha (Nat.pow_pos (by decide))) (Nat.le_add_right _ _)
    rw [e, ← Nat.toDigits_append_toDigits (by decide) hp (Nat.mod_lt _ (by decide)), toDigits_split ha k (b / 10) (by rw [Nat.pow_succ] at h; omega), digits, List.append_assoc, Nat.toDigits_of_lt_base (Nat.mod_lt _ (by decide))]
/-- `s.rjust(k, "0")` -/
def rjust (k : Nat) (s : List Char) : List Char := List.replicate (k - s.length) '0' ++ s
theorem rjust_ok : ∀ (k b : Nat), 0 < k → b < 10 ^ k → rjust k (Nat.toDigits 10 b) = digits k b
  | 1, b, _, h => by
    rw [Nat.pow_one] at h
    rw [rjust, Nat.toDigits_of_lt_base h]; simp [digits, Nat.mod_eq_of_lt h]
  | k + 2, b, _, h => by
    by_cases hb : b < 10
    · rw [rjust, Nat.toDigits_of_lt_base hb, digits, Nat.div_eq_of_lt hb, digits_zero, Nat.mod_eq_of_lt hb]; rfl
    · have ih := rjust_ok (k + 1) (b / 10) (by omega) (by rw [Nat.pow_succ] at h; omega)
      rw [digits, ← ih, rjust, rjust, Nat.toDigits_of_base_le (by decide) (by omega), List.length_append, List.length_singleton, show k + 2 - ((Nat.toDigits 10 (b / 10)).length + 1) = k + 1 - (Nat.toDigits 10 (b / 10)).length by omega, List.append_assoc]
-- model: `n.bit_length()` for `n` > 0 (Python reference, `int.bit_length`).
def HostPyBitLength (n : Nat) : Nat := n.log2 + 1


/-- What the halves are. -/
theorem halves {n half : Nat} (big : 100 ≤ n) (hh : HostPyBitLength n * 3 / 20 = half) :
    0 < half ∧ n % 10 ^ half < 10 ^ half ∧ 0 < n / 10 ^ half ∧ n / 10 ^ half < n ∧ n % 10 ^ half < n := by
  have n0 : n ≠ 0 := by omega
  have l6 : 6 ≤ n.log2 := (Nat.le_log2 n0).2 (by omega)
  rw [HostPyBitLength] at hh
  have h1 : 0 < half := by omega
  have h2 : 4 * half ≤ n.log2 := by omega
  have h3 : 10 ^ half ≤ n := Nat.le_trans (Nat.pow_le_pow_left (show 10 ≤ 2 ^ 4 by decide) half) (by rw [← Nat.pow_mul]; exact (Nat.le_log2 n0).1 h2)
  have h4 : 1 < 10 ^ half := Nat.one_lt_pow (by omega) (by decide)
  have h5 : n % 10 ^ half < 10 ^ half := Nat.mod_lt _ (by omega)
  exact ⟨h1, h5, Nat.div_pos h3 (by omega), Nat.div_lt_self (by omega) h4, by omega⟩
end Leanto.Backend.Python.Model.Runtime
