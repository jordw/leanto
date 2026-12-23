import Leanto.Backend.Java.JavaModel
import Leanto.Backend.TypeScript.TSString
/-!
# What Java has for arrays, bits and characters, for the proofs about Rt.java (JavaRtProof.lean)

A `String` is its UTF-16 units (TSString.lean).
-/
namespace Leanto.Backend.Java.Model.Runtime
open Leanto.Verification Correctness.Runtime.Java Correctness.Runtime.TSString
open Leanto.Backend.Dyn Leanto.Backend.Java.Model

theorem ofItems_of : ∀ {l : Val} {vs}, items l = some vs → l = ofItems vs := by
  intro l vs h
  fun_induction items l generalizing vs with
  | case1 => cases h; rfl
  | case2 h' t ih => obtain ⟨us, h1, rfl⟩ := Option.map_eq_some_iff.1 h; rw [ih h1]; rfl
  | case3 => cases h
theorem ofItems_append (vs us : List Val) (r : Val) : ofItems (vs ++ us) r = ofItems vs (ofItems us r) := by simp [ofItems]
def copyOf (xs : List Val) (n : Nat) : List Val := xs.take n ++ List.replicate (n - xs.length) .nil
/-- `System.arraycopy(ys, 0, r, n, ys.length)` -/
def arraycopy (ys r : List Val) (n : Nat) : List Val := r.take n ++ ys ++ r.drop (n + ys.length)
/-- `i.bitLength()`, of a number that isn't negative: the least `k` for which `i < 2 ^ k`. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1
theorem bits_le (n k : Nat) : bitLength n ≤ k ↔ n < 2 ^ k := by
  unfold bitLength; split
  · rename_i h; subst h; simp [Nat.pow_pos]
  · rename_i h; rw [Nat.add_one_le_iff, Nat.log2_lt h]
/-- (`intValue` of fewer than 32 bits is the number.) -/
def rt_index (i n : Nat) : Nat := if bitLength i < 32 then min i n else n
theorem index_is {i n : Nat} (h : n < 2 ^ 31) : rt_index i n = min i n := by
  unfold rt_index; split
  · rfl
  · rename_i hb; have : ¬ i < 2 ^ 31 := fun h => hb (by have := (bits_le i 31).2 h; omega)
    omega
/-- `Arrays.copyOfRange(xs, a, b)` -/
def rt_slice (xs : List Val) (i j : Nat) : List Val :=
  let n := xs.length; let b := rt_index j n; let a := min (rt_index i n) b
  (xs.drop a).take (b - a)
theorem slice {xs : List Val} {i j : Int} {v : Val} (hn : xs.length < 2 ^ 31) (h : fn "Rt.slice" [.tup xs, .int i, .int j] = some v) : some (.tup (rt_slice xs i.toNat j.toNat)) = some v := by
  replace h : (if 0 ≤ i ∧ 0 ≤ j then some (Val.tup ((xs.drop i.toNat).take (j.toNat - i.toNat))) else none) = some v := h
  split at h <;> cases h
  congr 2
  unfold rt_slice; dsimp only; rw [index_is hn, index_is hn]
  generalize i.toNat = i; generalize j.toNat = j
  by_cases h1 : i < j ∧ i < xs.length
  · rw [show min (min i xs.length) (min j xs.length) = i by omega]
    by_cases h2 : j ≤ xs.length
    · rw [show min j xs.length = j by omega]
    · rw [show min j xs.length = xs.length by omega, List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]
  · rw [show min j xs.length - min (min i xs.length) (min j xs.length) = 0 by omega, List.take_zero]
    by_cases h2 : i < j
    · rw [List.drop_eq_nil_of_le (by omega)]; simp
    · rw [show j - i = 0 by omega, List.take_zero]
def rt_isChar (c : Int) : Bool := decide (0 ≤ c) && decide (c < 0xD800) || decide (0xDFFF < c) && decide (c ≤ 0x10FFFF)
def rt_charOfNat (n : Nat) : Nat := if bitLength n > 21 then 0 else if rt_isChar n then n else 0
theorem charOfNat (n : Nat) : fn "Rt.charOfNat" [.int n] = some (.fix 32 (rt_charOfNat n)) := by
  show (if (0 : Int) ≤ n then some (Val.fix 32 (Java.charOfNat (n : Int).toNat)) else none) = _
  rw [ite_eq_left (by omega), Int.toNat_natCast]
  congr 2
  have hb : bitLength n > 21 ↔ 2 ^ 21 ≤ n := by have := bits_le n 21; omega
  unfold rt_charOfNat Java.charOfNat rt_isChar
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hb]
  split <;> split <;> (try split) <;> omega
/-- `s.codePointBefore(i)`: a trail surrogate after a lead surrogate is the pair's code point; any other unit is itself. -/
def codePointBefore (A : Units) (i : Nat) : Nat :=
  let y := A[i - 1]!; let x := A[i - 2]!
  if 0xDC00 ≤ y ∧ y ≤ 0xDFFF ∧ 2 ≤ i ∧ 0xD800 ≤ x ∧ x ≤ 0xDBFF then (x - 0xD800) * 0x400 + (y - 0xDC00) + 0x10000 else y
def charCount (c : Nat) : Nat := if 0xFFFF < c then 2 else 1
theorem before_enc (c : Char) (P S : Units) : codePointBefore (P ++ encCP c.val.toNat ++ S) (P.length + (encCP c.val.toNat).length) = c.val.toNat := by
  have hv := char_valid c
  generalize c.val.toNat = n at hv ⊢
  unfold encCP; split
  · rename_i h
    have e1 : (P ++ [n] ++ S)[P.length + [n].length - 1]! = n := by simp
    unfold codePointBefore; dsimp only
    rw [e1, ite_eq_right (by omega)]
  · rename_i h
    have e1 : (P ++ [0xD800 + (n - 0x10000) / 0x400, 0xDC00 + (n - 0x10000) % 0x400] ++ S)[P.length + [0xD800 + (n - 0x10000) / 0x400, 0xDC00 + (n - 0x10000) % 0x400].length - 1]! = 0xDC00 + (n - 0x10000) % 0x400 := by simp
    have e2 : (P ++ [0xD800 + (n - 0x10000) / 0x400, 0xDC00 + (n - 0x10000) % 0x400] ++ S)[P.length + [0xD800 + (n - 0x10000) / 0x400, 0xDC00 + (n - 0x10000) % 0x400].length - 2]! = 0xD800 + (n - 0x10000) / 0x400 := by simp
    unfold codePointBefore; dsimp only
    rw [e1, e2, ite_eq_left (by simp only [List.length_cons, List.length_nil]; omega)]; omega
theorem isChar_is {n : Nat} (h : n < 2 ^ 32) : rt_isChar (signed 32 n) = decide n.isValidChar := by
  rw [Bool.eq_iff_iff]; unfold rt_isChar signed Nat.isValidChar
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  split <;> omega
end Leanto.Backend.Java.Model.Runtime
