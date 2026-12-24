import Leanto.Backend.Go.GoStd
/-!
# What rt.go's `Slice` and `StrLt` give is Lean's

GoRtList.lean proves that the functions, as they are read from rt.go, return this.
-/
namespace RuntimeGo.Slice
variable {α : Type}

/-- `clampIndex` -/
def clamp (n : GoNat) (length : Nat) : Nat := let (v, ok) := natUint64 n; if ok ∧ v < length then v else length
theorem clamp_ok {n : GoNat} (hn : n.Ok) {l : Nat} (hl : l < 2 ^ 63) : clamp n l = min n.val l := by
  unfold clamp natUint64
  cases hb : n.big with
  | none => rw [val_none_nat hb]; simp; split <;> omega
  | some k => have := big_val_ge hn hb; simp [GoNat.val, hb]; omega
/-- `Slice` -/
def slice (xs : List α) (start stop : GoNat) : List α :=
  let a := clamp start xs.length; let b := clamp stop xs.length
  if a ≥ b then [] else (xs.take b).drop a
theorem slice_ok {top : Nat} (ht : top < 2 ^ 63) {xs : List α} {i j : GoNat} (hi : i.Ok) (hj : j.Ok) (hx : xs.length ≤ top) :
    slice xs i j = (xs.drop i.val).take (j.val - i.val) := by
  simp only [slice, clamp_ok hi (show xs.length < 2 ^ 63 by omega), clamp_ok hj (show xs.length < 2 ^ 63 by omega)]
  apply List.ext_getElem?
  intro k
  split
  · rw [List.getElem?_nil, List.getElem?_take, List.getElem?_drop]
    split
    · rw [List.getElem?_eq_none (by omega)]
    · rfl
  · rw [List.getElem?_drop, List.getElem?_take, List.getElem?_take, List.getElem?_drop]
    split <;> split <;> first | (congr 1; omega) | rfl | (rw [List.getElem?_eq_none (by omega)]) | (symm; rw [List.getElem?_eq_none (by omega)])

/-- `StrLt` -/
def strLt : List Char → List Char → Bool
  | _, [] => false
  | [], _ :: _ => true
  | x :: a, y :: b => if x.toNat ≠ y.toNat then decide (x.toNat < y.toNat) else strLt a b
theorem strLt_list : ∀ a b : List Char, strLt a b = true ↔ a < b
  | a, [] => by cases a <;> simp [strLt]
  | [], _ :: _ => by simp [strLt]
  | x :: a, y :: b => by
    rw [strLt, List.cons_lt_cons_iff]
    have h1 : x < y ↔ x.toNat < y.toNat := Iff.rfl
    have h2 : x = y ↔ x.toNat = y.toNat := ⟨fun h => h ▸ rfl, fun h => Char.ext (UInt32.toNat_inj.1 h)⟩
    rw [h1, h2]; split
    · rename_i h; simp [h]
    · rename_i h; have h := Decidable.not_not.1 h; simp [h, strLt_list a b]
theorem strLt_ok (a b : String) : strLt a.toList b.toList = decide (a < b) := by
  rw [Bool.eq_iff_iff, strLt_list, decide_eq_true_iff]; exact String.toList_lt_toList_iff

end RuntimeGo.Slice
