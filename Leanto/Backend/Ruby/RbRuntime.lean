import Leanto.Backend.Ruby.RbModel
/-!
# Lists, slices and bits, for the proofs about rt.rb (RbRtProof.lean)
-/
namespace Leanto.Backend.Ruby.Model.Runtime
open Leanto.Backend.Dyn Leanto.Backend.Ruby.Model

theorem items_ofItems (r : List Val) : ∀ vs, items (ofItems vs (ofItems r)) = some (vs ++ r)
  | [] => by induction r with | nil => rfl | cons v r ih => show items (cons v (ofItems r)) = _; rw [cons, items]; simpa [ofItems] using ih
  | v :: vs => by show items (cons v (ofItems vs (ofItems r))) = _; rw [cons, items, items_ofItems r vs]; rfl
theorem ofItems_of : ∀ {l : Val} {vs}, items l = some vs → l = ofItems vs := by
  intro l vs h
  fun_induction items l generalizing vs with
  | case1 => cases h; rfl
  | case2 h' t ih => obtain ⟨us, h1, rfl⟩ := Option.map_eq_some_iff.1 h; rw [ih h1]; rfl
  | case3 => cases h
theorem ofItems_append (vs us : List Val) (r : Val) : ofItems (vs ++ us) r = ofItems vs (ofItems us r) := by simp [ofItems]

/-- A slice, with its end no further than the array's. -/
def rt_arr_slice (xs : List Val) (a b : Int) : List Val :=
  let b := if b > xs.length then (xs.length : Int) else b
  if a ≥ b then [] else (xs.drop a.toNat).take (b - a).toNat
theorem arr_slice {is} {xs : List Val} {a b : Int} {v : Val} (h : fn is "Rt.arr_slice" [.tup xs, .int a, .int b] = some v) : some (.tup (rt_arr_slice xs a b)) = some v := by
  replace h : (if 0 ≤ a ∧ 0 ≤ b then some (Val.tup ((xs.drop a.toNat).take (b.toNat - a.toNat))) else none) = some v := h
  split at h <;> cases h
  rename_i hi
  congr 2
  unfold rt_arr_slice; dsimp only
  split <;> split
  · rw [List.drop_eq_nil_of_le (by omega)]; simp
  · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
  · rw [show b.toNat - a.toNat = 0 by omega]; simp
  · congr 1; omega

-- model: `n.bit_length` for `n` ≥ 0 (Ruby reference, `Integer#bit_length`): the least `k` for which `n < 2 ** k`.
def HostRbBitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1
theorem bits_le (n k : Nat) : HostRbBitLength n ≤ k ↔ n < 2 ^ k := by
  unfold HostRbBitLength; split
  · rename_i h; subst h; simp [Nat.pow_pos]
  · rename_i h; rw [Nat.add_one_le_iff, Nat.log2_lt h]
end Leanto.Backend.Ruby.Model.Runtime
