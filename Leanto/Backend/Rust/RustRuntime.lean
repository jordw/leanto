import Leanto.Backend.Rust.RustArray
import Leanto.Backend.Rust.RustNumber
import Leanto.Backend.Rust.RustModel
/-!
# What the model says of the runtime is what the runtime does

RustModel.lean says what each function of rt.rs and num.rs gives on values (`rt`, `static`, `method`, `binop`). Here each is what
the runtime's own function gives, as RustList.lean, RustArray.lean, RustNumber.lean, Rust.lean and RustStd.lean have it: for every
answer of `Arc::get_mut`, and for lists in blocks and numbers that are small or big, which the model doesn't tell apart.

`top` is `usize::MAX`. Taken for granted, besides what those files say: `String`'s and `Option`'s own functions, and `str_lt`:
that `<` of strings is the order of their characters.
-/
namespace Leanto.Backend.Rust.Model.Runtime
open Correctness.Runtime Correctness.Runtime.Rust Correctness.Runtime.RustList Correctness.Runtime.RustArray Correctness.Runtime.RustNumber Correctness.Runtime.RustStd Leanto.Verification

/-- How the model has what the runtime has. -/
def ofList (l : L Val) : Val := .list l.val
def ofChars (l : L Char) : Val := .list (l.val.map fun c => .chr c.toNat)
def ofNat (n : N) : Val := .nat n.val
def ofInt (n : Z) : Val := .int n.val

/-! ## Lists -/

theorem new_list : static ["rt", "List", "new"] [] = some (ofList .none) := rfl
theorem cons (a) (x : Val) {l : L Val} (h : l.Ok) : (L.cons a x l).Ok ∧ rt "cons" [x, ofList l] = some (ofList (L.cons a x l)) := by
  obtain ⟨h1, h2⟩ := L.cons_ok a x h
  refine ⟨h1, ?_⟩; unfold ofList; rw [h2]; cases x <;> simp [rt]
theorem is_empty {l : L Val} (h : l.Ok) : method (ofList l) "is_empty" [] = some (.bool l.isEmpty) := by
  rw [L.isEmpty_eq h]; simp [method, ofList]
theorem head {l : L Val} (h : l.Ok) : method (ofList l) "head" [] = l.head := by
  cases hv : l.val with
  | nil => cases l with
    | none => simp [method, ofList, L.head, L.val]
    | some i t n => have := L.isEmpty_eq h; rw [hv] at this; cases this
  | cons x xs => rw [(L.uncons h hv).1]; simp [method, ofList, hv]
theorem tail {l : L Val} (h : l.Ok) : (∀ t, l.tail = some t → t.Ok) ∧ method (ofList l) "tail" [] = l.tail.map ofList := by
  cases hv : l.val with
  | nil => cases l with
    | none => simp [method, ofList, L.tail, L.val]
    | some i t n => have := L.isEmpty_eq h; rw [hv] at this; cases this
  | cons x xs =>
    obtain ⟨t, a, b, c⟩ := (L.uncons h hv).2
    rw [a]; exact ⟨fun _ e => by cases e; exact b, by simp [method, ofList, hv, c]⟩
theorem nth (l : L Val) (n : Nat) : method (ofList l) "nth" [.lit n] = RustArray.nth l n := by rw [nth_ok]; simp [method, ofList]
theorem ends_at (l : L Val) (n : Nat) : method (ofList l) "ends_at" [.lit n] = some (.bool (endsAt l n)) := by rw [endsAt_ok]; simp [method, ofList]
theorem reverse (a alone) {l : L Val} (h : l.Ok) :
    (RustArray.reverse a alone l).Ok ∧ rt "reverse" [ofList l] = some (ofList (RustArray.reverse a alone l)) := by
  obtain ⟨h1, h2⟩ := reverse_ok a alone h; exact ⟨h1, by simp [rt, ofList, h2]⟩
theorem reverse_onto (a alone) {l r : L Val} (h : l.Ok) (h' : r.Ok) :
    (L.reverseOnto a alone l r).Ok ∧ rt "reverse_onto" [ofList l, ofList r] = some (ofList (L.reverseOnto a alone l r)) := by
  obtain ⟨h1, h2⟩ := L.reverseOnto_ok a alone h h'; exact ⟨h1, by simp [rt, ofList, h2]⟩

/-! ## Arrays -/

theorem new_array : static ["rt", "Array", "new"] [] = some (.arr []) := rfl
theorem push (x : Val) (xs : List Val) : rt "push" [x, .arr xs] = some (.arr (RustArray.push x xs)) := by cases x <;> simp [rt, RustArray.push]
theorem append (xs ys : List Val) : rt "append" [.arr xs, .arr ys] = some (.arr (RustArray.append xs ys)) := by simp [rt, RustArray.append]
theorem array (l : L Val) : rt "array" [ofList l] = some (.arr (RustArray.array l)) := by rw [array_ok]; simp [rt, ofList]
theorem list_of (xs : List Val) : (listOf xs).Ok ∧ rt "list_of" [.arr xs] = some (ofList (listOf xs)) :=
  ⟨(ofVec_ok xs).1, by simp [rt, ofList, listOf, (ofVec_ok xs).2]⟩
theorem into_vec (xs : List Val) : rt "into_vec" [.arr xs] = some (.arr (intoVec xs)) := by simp [rt, intoVec]
section
variable {top : Nat} (ht : top < 2 ^ 64) {xs : List Val} (hx : xs.length ≤ top)
include ht hx
theorem size : method (.arr xs) "size" [] = some (ofNat (RustArray.size xs)) := by simp [method, ofNat, (size_ok ht hx).2]
theorem set {i : N} (hi : i.Ok) (x : Val) : rt "set" [ofNat i, x, .arr xs] = (RustArray.set top i x xs).map .arr := by
  rw [set_ok ht hi x hx]; simp only [rt, ofNat]; by_cases h : i.val < xs.length <;> simp [h]
theorem slice {i j : N} (hi : i.Ok) (hj : j.Ok) : rt "slice" [.arr xs, ofNat i, ofNat j] = some (.arr (RustArray.slice top xs i j)) := by
  rw [slice_ok ht hi hj hx]; simp [rt, ofNat]
/-- `xs[rt::index(i)]`: the model has the number that `i` is, which finds the same element, or none. -/
theorem index {i : N} (hi : i.Ok) : ∃ n, rt "index" [ofNat i] = some (.u 0 n) ∧ xs[n]? = xs[RustArray.index top i]? :=
  ⟨i.val, by simp [rt, ofNat], (get_index ht hi hx).symm⟩
end

/-! ## Strings and characters -/

theorem chars (s : String) : rt "chars" [.str s] = some (ofChars (RustArray.chars s)) := by simp [rt, ofChars, (chars_ok s).2]
theorem chars_of (l : List Char) : Model.chars (l.map fun c => .chr c.toNat) = some l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have hc : c.toNat.isValidChar := c.valid
    rw [List.map_cons, Model.chars, ite_eq_left hc, ih, Char.ofNat_toNat]; rfl
theorem string (l : L Char) : rt "string" [ofChars l] = some (.str (RustArray.string l)) := by
  rw [string_ok]; simp only [rt, ofChars, ite_true, chars_of]; rfl
theorem char_of_nat {n : N} (h : n.Ok) : rt "char_of_nat" [ofNat n] = some (.chr (charOfNat n).toNat) := by
  rw [charOfNat_correct h]; simp [rt, ofNat]

/-! ## Numbers -/

theorem natLit {s : String} {v} (h : static ["Nat", "lit"] [.str s] = some v) : ∃ n, natParse s.toList = some n ∧ n.Ok ∧ v = ofNat n := by
  obtain ⟨m, hm, rfl⟩ : ∃ m, decimal s.toList = some m ∧ Val.nat m = v := by simpa [static] using h
  obtain ⟨n, a, b, c⟩ := natParse_ok hm; exact ⟨n, a, b, by rw [ofNat, c]⟩
theorem intLit {s : String} {v} (h : static ["Int", "lit"] [.str s] = some v) : ∃ n, intParse s.toList = some n ∧ n.Ok ∧ v = ofInt n := by
  obtain ⟨m, hm, rfl⟩ : ∃ m, signed s.toList = some m ∧ Val.int m = v := by simpa [static] using h
  obtain ⟨n, a, b, c⟩ := intParse_ok hm; exact ⟨n, a, b, by rw [ofInt, c]⟩
theorem nat_to_string (n : N) : method (ofNat n) "to_string" [] = some (.str (natToString n)) := by rw [natToString_ok]; simp [method, ofNat]
theorem int_from {n : N} (h : n.Ok) : (Z.ofNat n).Ok ∧ static ["Int", "from"] [ofNat n] = some (ofInt (Z.ofNat n)) :=
  ⟨(Z.ofNat_spec h).1, by simp [static, ofNat, ofInt, (Z.ofNat_spec h).2]⟩
theorem to_nat {n : Z} (h : n.Ok) : (Z.toNat n).Ok ∧ method (ofInt n) "to_nat" [] = some (ofNat (Z.toNat n)) :=
  ⟨(Z.toNat_spec h).1, by simp [method, ofNat, ofInt, (Z.toNat_spec h).2]⟩
theorem wrapping {n : N} (h : n.Ok) {m w} (hm : Model.wrapping m = some w) :
    method (ofNat n) m [] = some (.u w (n.toU64Wrapping % 2 ^ w)) := by
  have hw : w ≤ 64 ∧ m ≠ "to_string" ∧ m ≠ "clone" ∧ m ≠ "as_ref" ∧ m ≠ "to_owned" := by
    unfold Model.wrapping at hm
    repeat' (split at hm; · subst_vars; cases hm; decide)
    cases hm
  have e : n.toU64Wrapping % 2 ^ w = n.val % 2 ^ w := by
    rw [N.toU64Wrapping_spec h, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw.1)]
  simp [method, ofNat, hw, hm, e]
section
variable {a b : N} (ha : a.Ok) (hb : b.Ok)
include ha hb
theorem nat_add : (natAdd a b).Ok ∧ binop "+" (ofNat a) (ofNat b) = some (ofNat (natAdd a b)) := by
  obtain ⟨h1, h2⟩ := natAdd_spec ha hb; exact ⟨h1, by simp [binop, like, ofNat, h2]⟩
theorem nat_sub : (natSub a b).Ok ∧ binop "-" (ofNat a) (ofNat b) = some (ofNat (natSub a b)) := by
  obtain ⟨h1, h2⟩ := natSub_spec ha hb; exact ⟨h1, by simp [binop, like, ofNat, h2]⟩
theorem nat_mul : (natMul a b).Ok ∧ binop "*" (ofNat a) (ofNat b) = some (ofNat (natMul a b)) := by
  obtain ⟨h1, h2⟩ := natMul_spec ha hb; exact ⟨h1, by simp [binop, like, ofNat, h2]⟩
theorem nat_div : (natDiv a b).Ok ∧ binop "/" (ofNat a) (ofNat b) = some (ofNat (natDiv a b)) := by
  obtain ⟨h1, h2⟩ := natDiv_spec ha hb; exact ⟨h1, by simp [binop, like, ofNat, h2]⟩
theorem nat_rem : (natRem a b).Ok ∧ binop "%" (ofNat a) (ofNat b) = some (ofNat (natRem a b)) := by
  obtain ⟨h1, h2⟩ := natRem_spec ha hb; exact ⟨h1, by simp [binop, like, ofNat, h2]⟩
theorem nat_compare (o : String) (ho : o ∉ ["+", "-", "*", "/", "%"]) :
    binop o (ofNat a) (ofNat b) = compare o (natCmp a b == .lt) (decide (a = b)) := by
  simp at ho
  rw [natCmp_spec ha hb, natEq_spec ha hb]
  have e : (Ord.compare a.val b.val == Ordering.lt) = decide (a.val < b.val) := by
    rw [Bool.eq_iff_iff]; simp [Nat.compare_eq_lt]
  rw [e]; simp [binop, like, ofNat, ho]
end
section
variable {a b : Z} (ha : a.Ok) (hb : b.Ok)
include ha hb
theorem int_add : (intAdd a b).Ok ∧ binop "+" (ofInt a) (ofInt b) = some (ofInt (intAdd a b)) := by
  obtain ⟨h1, h2⟩ := intAdd_spec ha hb; exact ⟨h1, by simp [binop, like, ofInt, h2]⟩
theorem int_sub : (intSub a b).Ok ∧ binop "-" (ofInt a) (ofInt b) = some (ofInt (intSub a b)) := by
  obtain ⟨h1, h2⟩ := intSub_spec ha hb; exact ⟨h1, by simp [binop, like, ofInt, h2]⟩
theorem int_mul : (intMul a b).Ok ∧ binop "*" (ofInt a) (ofInt b) = some (ofInt (intMul a b)) := by
  obtain ⟨h1, h2⟩ := intMul_spec ha hb; exact ⟨h1, by simp [binop, like, ofInt, h2]⟩
theorem int_div : (intDiv a b).Ok ∧ binop "/" (ofInt a) (ofInt b) = some (ofInt (intDiv a b)) := by
  obtain ⟨h1, h2⟩ := intDiv_spec ha hb; exact ⟨h1, by simp [binop, like, ofInt, h2]⟩
theorem int_rem : (intRem a b).Ok ∧ binop "%" (ofInt a) (ofInt b) = some (ofInt (intRem a b)) := by
  obtain ⟨h1, h2⟩ := intRem_spec ha hb; exact ⟨h1, by simp [binop, like, ofInt, h2]⟩
theorem int_compare (o : String) (ho : o ∉ ["+", "-", "*", "/", "%"]) :
    binop o (ofInt a) (ofInt b) = compare o (intCmp a b == .lt) (decide (a = b)) := by
  simp at ho
  rw [intCmp_spec a b, intEq_spec ha hb]
  have e : (Ord.compare a.val b.val == Ordering.lt) = decide (a.val < b.val) := by
    rw [Bool.eq_iff_iff]; simp [Int.compare_eq_lt]
  rw [e]; simp [binop, like, ofInt, ho]
end

end Leanto.Backend.Rust.Model.Runtime
