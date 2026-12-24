import Leanto.Backend.Go.GoSlice
import Leanto.Backend.Go.GoDigits
import Leanto.Backend.Go.GoModel
/-!
# What the model says of the runtime is what the runtime does

GoModel.lean says what each function of rt.go, num.go and chars.go gives on values (`rt`, `method`, `make`). Here each is what the
runtime's own function gives, as GoSlice.lean, GoDigits.lean, Go.lean, GoStd.lean and GoChars.lean have it: whether a number is
small or big, and however a list of characters is held, which the model doesn't tell apart.

`top` is `math.MaxInt`. Taken for granted, besides what those files say: `Some`, `PairOf`, `Cons` and `Same` make the values that they
are written to make; `HostStr` gives a string that it lets through; the words of a big number are the same where the number is.
-/
namespace Leanto.Backend.Go.Model.Runtime
open RuntimeGo RuntimeGo.Slice RuntimeGo.Digits Leanto.Verification

/-- How the model has what the runtime has. -/
def ofNat (n : GoNat) : Val := .nat n.val
def ofInt (n : GoInt) : Val := .int n.val
def ofList (l : List Val) : Val := ofItems l
def ofRunes (l : List Char) : Val := .chars (l.map (·.toNat))
def ofChars (H : Chars.Heap) (l : Chars.C) : Val := ofRunes (l.val H)

/-! ## Lists and slices -/

theorem items_ofList : ∀ l : List Val, items (ofList l) = some l
  | [] => rfl
  | x :: l => by show items (Model.cons x (ofList l)) = _; simp only [Model.cons, items, items_ofList l]; rfl
theorem ofList_append (l r : List Val) : ofItems l (ofList r) = ofList (l ++ r) := by simp [ofList, ofItems]
theorem ofList_cases (l : List Val) : ofList l = .nil ∨ ∃ v, ofList l = .ptr v := by cases l with | nil => exact .inl rfl | cons x l => exact .inr ⟨_, rfl⟩
/- source: Leanto/Backend/Go/rt/rt.go
func Cons[T any](head T, tail *List[T]) *List[T] { return &List[T]{head, tail} }
-/
theorem cons (x : Val) (l : List Val) : rt "Cons" [x, ofList l] = some (ofList (x :: l)) := by cases x <;> simp [rt, ofList, ofItems]
theorem to_list (xs : List Val) : rt "ToList" [.arr xs] = (Slice.toList xs).map ofList := by simp [rt, toList_ok, ofList]
theorem of_list (l : List Val) : rt "OfList" [ofList l] = some (.arr (Slice.ofList l)) := by
  have h := items_ofList l
  rcases ofList_cases l with e | ⟨v, e⟩ <;> rw [e] at h ⊢ <;> simp [rt, h, ofList_ok]
theorem reverse (l : List Val) : rt "Reverse" [ofList l] = (Slice.reverse l).map ofList := by
  have h := items_ofList l
  rcases ofList_cases l with e | ⟨v, e⟩ <;> rw [e] at h ⊢ <;> simp [rt, h, Slice.reverse_ok, ofList]
theorem reverse_onto (l r : List Val) : rt "ReverseOnto" [ofList l, ofList r] = (Slice.reverseOnto l r).map ofList := by
  simp [rt, items_ofList, reverseOnto_ok, ofList_append]
theorem push (xs : List Val) (x : Val) : rt "Push" [.arr xs, x] = (Slice.push xs x).map .arr := by cases x <;> simp [rt, push_ok]
theorem append (xs ys : List Val) : rt "Append" [.arr xs, .arr ys] = some (.arr (Slice.append xs ys)) := by simp [rt, append_ok]
section
variable {top : Nat} (ht : top < 2 ^ 63) {xs : List Val} (hx : xs.length ≤ top)
include ht hx
theorem length : (len xs).Ok ∧ rt "Len" [.arr xs] = some (ofNat (len xs)) := ⟨(len_ok ht hx).1, by simp [rt, ofNat, (len_ok ht hx).2]⟩
theorem set_at {i : GoNat} (hi : i.Ok) (x : Val) : rt "SetAt" [.arr xs, ofNat i, x] = (setAt top xs i x).map .arr := by
  rw [setAt_ok ht hi x hx]; simp only [rt, ofNat]; by_cases h : i.val < xs.length <;> simp [h]
theorem slice {i j : GoNat} (hi : i.Ok) (hj : j.Ok) : rt "Slice" [.arr xs, ofNat i, ofNat j] = some (.arr (Slice.slice xs i j)) := by
  rw [slice_ok ht hi hj hx]; simp [rt, ofNat]
/-- `xs[i.Int()]`: the model has the number that `i` is, which finds the same element, or none. -/
theorem index {i : GoNat} (hi : i.Ok) : ∃ n, method (ofNat i) "Int" [] = some (.index n) ∧ xs[n]? = (int top i).bind fun i => xs[i]? :=
  ⟨i.val, by simp [method, ofNat], (index_ok ht hi hx).symm⟩
end

/-! ## Strings and characters -/

theorem str_lt (a b : String) : rt "StrLt" [.str a, .str b] = some (.bool (strLt a.toList b.toList)) := by simp [rt, strLt_ok]
theorem char_of_nat {n : GoNat} (h : n.Ok) : rt "CharOfNat" [ofNat n] = some (.chr (goCharOfNat n)) := by
  have e : (Char.ofNat (goCharOfNat n)).toNat = goCharOfNat n := by
    have v : (goCharOfNat n).isValidChar := by
      unfold goCharOfNat; dsimp only; split
      · decide
      · split
        · rename_i h; unfold Nat.isValidChar; omega
        · decide
    rw [Char.ofNat, dite_eq_left v]; exact UInt32.toNat_ofNatLT
  simp only [rt, ofNat, ite_true]; rw [← goCharOfNat_spec h, e]
theorem host_char (c : Nat) : rt "HostChar" [.chr c] = (hostChar c).map .chr := by
  rw [hostChar_ok]; simp only [rt]; by_cases h : c.isValidChar <;> simp [h]
theorem host_str (s : String) : rt "HostStr" [.str s] = some (.str s) := by simp [rt]

theorem runes_of (l : List Char) : runes (l.map fun c => .chr c.toNat) = some (l.map (·.toNat)) := by
  induction l with | nil => rfl | cons c l ih => rw [List.map_cons, runes, ih]; rfl
theorem text_of (l : List Char) : text (l.map (·.toNat)) = some (.str (String.ofList l)) := by
  have h : (l.map (·.toNat)).all (fun n => decide n.isValidChar) = true := by
    simp only [List.all_map, List.all_eq_true, Function.comp_apply, decide_eq_true_eq]; exact fun c _ => c.valid
  rw [text, ite_eq_left h, List.map_map]
  congr 3
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left fun c _ => Char.ofNat_toNat c
section
variable {H : Chars.Heap} {l r : Chars.C}
theorem no_chars : make "rt.Chars" [] = some (ofChars H (.plain [])) := by simp [make, ofChars, ofRunes, (Chars.of_ok H []).2]
theorem str_chars (s : String) : (Chars.C.plain s.toList).Ok H ∧ rt "StrChars" [.str s] = some (ofChars H (.plain s.toList)) :=
  ⟨(Chars.of_ok H _).1, by simp [rt, ofChars, ofRunes, (Chars.of_ok H _).2]⟩
theorem is_empty (h : l.Ok H) : method (ofChars H l) "IsEmpty" [] = some (.bool (Chars.isEmpty H l)) := by
  rw [Chars.isEmpty_ok h]; cases e : l.val H <;> simp [method, ofChars, ofRunes, e]
/-- Of a list that isn't empty: of one that is, neither the model nor Go has a head or a tail. -/
theorem head_tail (h : l.Ok H) (ne : l.val H ≠ []) : method (ofChars H l) "Head" [] = (Chars.head H l).map (.chr ·.toNat) ∧
    (Chars.tail H l).Ok H ∧ method (ofChars H l) "Tail" [] = some (ofChars H (Chars.tail H l)) := by
  cases e : l.val H with
  | nil => exact (ne e).elim
  | cons c cs =>
    obtain ⟨a, b, d⟩ := Chars.uncons h e
    refine ⟨by simp [method, ofChars, ofRunes, e, a], b, by simp [method, ofChars, ofRunes, e, d]⟩
/-- `r.1` is memory after it, where every other list is what it was (`Chars.Grows.list`). -/
theorem cons_char (fits short) (c : Char) (h : l.Ok H) : let r := Chars.cons fits short H c l
    Chars.Grows H r.1 ∧ r.2.Ok r.1 ∧ rt "ConsChar" [.chr c.toNat, ofChars H l] = some (ofChars r.1 r.2) := by
  obtain ⟨a, b, d⟩ := Chars.cons_ok fits short (c := c) h
  refine ⟨a, b, ?_⟩; simp only [ofChars, d]; simp [rt, ofRunes]
theorem str_of_chars : rt "StrOfChars" [ofChars H l] = some (.str (String.ofList (Chars.strOf H l))) := by
  rw [Chars.strOf_ok]; simp only [rt, ofChars, ofRunes, ite_true, text_of]
theorem slice_of_chars : rt "SliceOfChars" [ofChars H l] = some (.arr ((Chars.strOf H l).map fun c => .chr c.toNat)) := by
  rw [Chars.strOf_ok]; simp [rt, ofChars, ofRunes, Function.comp_def]
theorem reverse_chars (h : l.Ok H) : (Chars.reverse H l).Ok H ∧ rt "ReverseChars" [ofChars H l] = some (ofChars H (Chars.reverse H l)) := by
  obtain ⟨a, b⟩ := Chars.reverse_ok h; exact ⟨a, by simp [rt, ofChars, ofRunes, b]⟩
theorem reverse_chars_onto (h : l.Ok H) (h' : r.Ok H) :
    (Chars.reverseOnto H l r).Ok H ∧ rt "ReverseCharsOnto" [ofChars H l, ofChars H r] = some (ofChars H (Chars.reverseOnto H l r)) := by
  obtain ⟨a, b⟩ := Chars.reverseOnto_ok h h'; exact ⟨a, by simp [rt, ofChars, ofRunes, b]⟩
end

/-! ## Numbers -/

theorem nat_of_string {s : String} {v} (h : rt "NatFromString" [.str s] = some v) : ∃ n, natFromString s.toList = some n ∧ n.Ok ∧ v = ofNat n := by
  obtain ⟨m, hm, rfl⟩ : ∃ m, decimal s.toList = some m ∧ Val.nat m = v := by simpa [rt] using h
  obtain ⟨n, a, b, c⟩ := natFromString_ok hm; exact ⟨n, a, b, by rw [ofNat, c]⟩
theorem int_of_string {s : String} {v} (h : rt "IntFromString" [.str s] = some v) : ∃ n, intFromString s.toList = some n ∧ n.Ok ∧ v = ofInt n := by
  obtain ⟨m, hm, rfl⟩ : ∃ m, signed s.toList = some m ∧ Val.int m = v := by simpa [rt] using h
  obtain ⟨n, a, b, c⟩ := intFromString_ok hm; exact ⟨n, a, b, by rw [ofInt, c]⟩
/- source: Leanto/Backend/Go/rt/num.go
func NatOf(n uint64) Nat { return Nat{small: n} }
-/
theorem nat_of {n : Nat} (h : n < 2 ^ 64) : (⟨n, none⟩ : GoNat).Ok ∧ rt "NatOf" [.u 64 n] = some (ofNat ⟨n, none⟩) := ⟨h, by simp [rt, ofNat, GoNat.val]⟩
theorem nat_of_lit {i : Int} {v} (h : rt "NatOf" [.lit i] = some v) : (⟨i.toNat, none⟩ : GoNat).Ok ∧ v = ofNat ⟨i.toNat, none⟩ := by
  simp [rt] at h; obtain ⟨⟨a, b⟩, rfl⟩ := h; exact ⟨show i.toNat < 2 ^ 64 by omega, rfl⟩
/- source: Leanto/Backend/Go/rt/num.go
func IntOf(n int64) Int { return Int{small: n} }
-/
theorem int_of_lit {i : Int} {v} (h : rt "IntOf" [.lit i] = some v) : (⟨i, none⟩ : GoInt).Ok ∧ v = ofInt ⟨i, none⟩ := by
  simp [rt] at h; obtain ⟨⟨a, b⟩, rfl⟩ := h; exact ⟨show -2 ^ 63 ≤ i ∧ i < 2 ^ 63 by omega, rfl⟩
theorem nat_string {n : GoNat} (h : n.Ok) : method (ofNat n) "String" [] = some (.str (goNatString n)) := by rw [goNatString_spec h]; simp [method, ofNat]
theorem to_int {n : GoNat} (h : n.Ok) : (natToInt n).Ok ∧ method (ofNat n) "ToInt" [] = some (ofInt (natToInt n)) :=
  ⟨(natToInt_correct n h).1, by simp [method, ofNat, ofInt, (natToInt_correct n h).2]⟩
theorem low64 {n : GoNat} (h : n.Ok) : method (ofNat n) "Low64" [] = some (.u 64 (natLow64 n)) := by rw [natLow64_eq h]; simp [method, ofNat]
theorem to_nat {n : GoInt} (h : n.Ok) : (intToNat n).Ok ∧ method (ofInt n) "ToNat" [] = some (ofNat (intToNat n)) :=
  ⟨(intToNat_correct n h).1, by simp [method, ofNat, ofInt, (intToNat_correct n h).2]⟩
theorem nat_ext {a b : GoNat} (ha : a.Ok) (hb : b.Ok) : a = b ↔ a.val = b.val := by
  refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
  obtain ⟨s, m⟩ := a; obtain ⟨t, n⟩ := b
  cases m <;> cases n <;> simp only [GoNat.Ok, GoNat.val, Option.getD_some, Option.getD_none] at ha hb h
  · rw [h]
  · omega
  · omega
  · subst h; rw [ha.2, hb.2]
theorem int_ext {a b : GoInt} (ha : a.Ok) (hb : b.Ok) : a = b ↔ a.val = b.val := by
  refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
  obtain ⟨s, m⟩ := a; obtain ⟨t, n⟩ := b
  cases m <;> cases n <;> simp only [GoInt.Ok, GoInt.val, Option.getD_some, Option.getD_none] at ha hb h
  · rw [h]
  · omega
  · omega
  · subst h; rw [ha.2, hb.2]
section
variable {a b : GoNat} (ha : a.Ok) (hb : b.Ok)
include ha hb
theorem nat_add : (natAdd a b).Ok ∧ method (ofNat a) "Add" [ofNat b] = some (ofNat (natAdd a b)) :=
  ⟨(natAdd_correct a b ha hb).1, by simp [method, ofNat, (natAdd_correct a b ha hb).2]⟩
theorem nat_sub : (natSub a b).Ok ∧ method (ofNat a) "Sub" [ofNat b] = some (ofNat (natSub a b)) :=
  ⟨(natSub_correct a b ha hb).1, by simp [method, ofNat, (natSub_correct a b ha hb).2]⟩
theorem nat_mul : (natMul a b).Ok ∧ method (ofNat a) "Mul" [ofNat b] = some (ofNat (natMul a b)) :=
  ⟨(natMul_correct a b ha hb).1, by simp [method, ofNat, (natMul_correct a b ha hb).2]⟩
theorem nat_div : (natDiv a b).Ok ∧ method (ofNat a) "Div" [ofNat b] = some (ofNat (natDiv a b)) :=
  ⟨(natDiv_correct a b ha hb).1, by simp [method, ofNat, (natDiv_correct a b ha hb).2]⟩
theorem nat_mod : (natMod a b).Ok ∧ method (ofNat a) "Mod" [ofNat b] = some (ofNat (natMod a b)) :=
  ⟨(natMod_correct a b ha hb).1, by simp [method, ofNat, (natMod_correct a b ha hb).2]⟩
/-- `==`, which compares the two structures. -/
theorem nat_eq [Decidable (a = b)] (o : String) : binop o (ofNat a) (ofNat b) = plainEq o (decide (a = b)) := by
  simp [binop, like, ofNat, nat_ext ha hb]
end
/- source: Leanto/Backend/Go/rt/num.go
func (n Nat) Lt(m Nat) bool { return n.Cmp(m) < 0 }
-/
theorem nat_lt (a b : GoNat) : method (ofNat a) "Lt" [ofNat b] = some (.bool (decide (natCmp a b < 0))) := by
  simp only [natCmp_lt_iff]; simp [method, ofNat]
/- source: Leanto/Backend/Go/rt/num.go
func (n Nat) Le(m Nat) bool { return n.Cmp(m) <= 0 }
-/
theorem nat_le (a b : GoNat) : method (ofNat a) "Le" [ofNat b] = some (.bool (decide (natCmp a b ≤ 0))) := by
  have : natCmp a b ≤ 0 ↔ a.val ≤ b.val := by rw [natCmp_correct]; split <;> (try split) <;> omega
  simp only [this]; simp [method, ofNat]
section
variable {a b : GoInt} (ha : a.Ok) (hb : b.Ok)
include ha hb
theorem int_add : (intAdd a b).Ok ∧ method (ofInt a) "Add" [ofInt b] = some (ofInt (intAdd a b)) :=
  ⟨(intAdd_correct a b ha hb).1, by simp [method, ofInt, (intAdd_correct a b ha hb).2]⟩
theorem int_sub : (intSub a b).Ok ∧ method (ofInt a) "Sub" [ofInt b] = some (ofInt (intSub a b)) :=
  ⟨(intSub_correct a b ha hb).1, by simp [method, ofInt, (intSub_correct a b ha hb).2]⟩
theorem int_mul : (intMul a b).Ok ∧ method (ofInt a) "Mul" [ofInt b] = some (ofInt (intMul a b)) :=
  ⟨(intMul_correct a b ha hb).1, by simp [method, ofInt, (intMul_correct a b ha hb).2]⟩
theorem int_div : (intDiv a b).Ok ∧ method (ofInt a) "Div" [ofInt b] = some (ofInt (intDiv a b)) :=
  ⟨(intDiv_correct a b ha hb).1, by simp [method, ofInt, (intDiv_correct a b ha hb).2]⟩
theorem int_mod : (intMod a b).Ok ∧ method (ofInt a) "Mod" [ofInt b] = some (ofInt (intMod a b)) :=
  ⟨(intMod_correct a b ha hb).1, by simp [method, ofInt, (intMod_correct a b ha hb).2]⟩
theorem int_eq [Decidable (a = b)] (o : String) : binop o (ofInt a) (ofInt b) = plainEq o (decide (a = b)) := by
  simp [binop, like, ofInt, int_ext ha hb]
end
/- source: Leanto/Backend/Go/rt/num.go
func (a Int) Lt(b Int) bool { return a.Cmp(b) < 0 }
-/
theorem int_lt (a b : GoInt) : method (ofInt a) "Lt" [ofInt b] = some (.bool (decide (intCmp a b < 0))) := by
  have : intCmp a b < 0 ↔ a.val < b.val := by rw [intCmp_correct]; split <;> (try split) <;> omega
  simp only [this]; simp [method, ofInt]
/- source: Leanto/Backend/Go/rt/num.go
func (a Int) Le(b Int) bool { return a.Cmp(b) <= 0 }
-/
theorem int_le (a b : GoInt) : method (ofInt a) "Le" [ofInt b] = some (.bool (decide (intCmp a b ≤ 0))) := by
  have : intCmp a b ≤ 0 ↔ a.val ≤ b.val := by rw [intCmp_correct]; split <;> (try split) <;> omega
  simp only [this]; simp [method, ofInt]

end Leanto.Backend.Go.Model.Runtime
