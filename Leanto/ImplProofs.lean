import Leanto.Impl

/-!
# Proofs: `Leanto.Impl` agrees with Lean's library

Each theorem states that a definition there is the library's function, for every argument: on a `String`, and with `Slice.copy` on a
`String.Slice`. `…P` takes a predicate.
-/

namespace Leanto.Impl.Proofs

open Leanto.Impl String

/-! ## List facts -/

theorem dropWhile_append_of_all {p : Char → Bool} :
    ∀ {a b : List Char}, a.all p = true → b.head?.any p = false →
      (a ++ b).dropWhile p = b ∧ (a ++ b).takeWhile p = a
  | [], [], _, _ => by simp
  | [], c :: cs, _, hb => by simp_all
  | c :: cs, b, ha, hb => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    have := dropWhile_append_of_all (b := b) ha.2 hb
    simp [ha.1, this]

theorem toList_ext {s t : String} (h : s.toList = t.toList) : s = t := String.toList_injective h

/-! ## Prefixes and suffixes (`startsWith`, `endsWith`, `isPrefixOf`) -/

theorem stringStartsWith_slice (s : Slice) (pat : String) :
    s.startsWith pat = stringStartsWith s.copy pat := by
  rw [Bool.eq_iff_iff, Slice.startsWith_string_iff, stringStartsWith, List.isPrefixOf_iff_prefix]

theorem stringStartsWith_eq (s pat : String) : s.startsWith pat = stringStartsWith s pat := by
  rw [← startsWith_toSlice, stringStartsWith_slice, copy_toSlice]

theorem stringStartsWith_isPrefixOf (pat s : String) : pat.isPrefixOf s = stringStartsWith s pat :=
  stringStartsWith_eq s pat

theorem stringEndsWith_slice (s : Slice) (pat : String) :
    s.endsWith pat = stringEndsWith s.copy pat := by
  rw [Bool.eq_iff_iff, Slice.endsWith_string_iff, stringEndsWith, List.isPrefixOf_iff_prefix,
    List.reverse_prefix]

theorem stringEndsWith_eq (s pat : String) : s.endsWith pat = stringEndsWith s pat := by
  rw [← endsWith_toSlice, stringEndsWith_slice, copy_toSlice]

/-! ## `take`, `drop`, `takeEnd`, `dropEnd` -/

theorem stringTake_slice (s : Slice) (n : Nat) : (s.take n).copy = stringTake s.copy n :=
  toList_ext (by simp [stringTake])

theorem stringTake_eq (s : String) (n : Nat) : (s.take n).copy = stringTake s n :=
  toList_ext (by simp [stringTake])

theorem stringDrop_slice (s : Slice) (n : Nat) : (s.drop n).copy = stringDrop s.copy n :=
  toList_ext (by simp [stringDrop])

theorem stringDrop_eq (s : String) (n : Nat) : (s.drop n).copy = stringDrop s n :=
  toList_ext (by simp [stringDrop])

theorem stringTakeEnd_slice (s : Slice) (n : Nat) : (s.takeEnd n).copy = stringTakeEnd s.copy n :=
  toList_ext (by simp [stringTakeEnd])

theorem stringTakeEnd_eq (s : String) (n : Nat) : (s.takeEnd n).copy = stringTakeEnd s n :=
  toList_ext (by simp [stringTakeEnd])

theorem stringDropEnd_slice (s : Slice) (n : Nat) : (s.dropEnd n).copy = stringDropEnd s.copy n :=
  toList_ext (by simp [stringDropEnd])

theorem stringDropEnd_eq (s : String) (n : Nat) : (s.dropEnd n).copy = stringDropEnd s n :=
  toList_ext (by simp [stringDropEnd])

/-! ## `takeWhile`, `dropWhile` with a predicate -/

theorem takeWhile_dropWhile_toList (s : String) (p : Char → Bool) :
    s.toList.dropWhile p = (s.dropWhile p).copy.toList ∧
      s.toList.takeWhile p = (s.takeWhile p).copy.toList := by
  have h₁ := congrArg String.toList (takeWhile_append_dropWhile (s := s) (pat := p))
  have h₂ : (s.takeWhile p).copy.toList.all p = true := by
    have := all_takeWhile (s := s) (pat := p)
    rwa [Slice.all_bool_eq] at this
  have h₃ : (s.dropWhile p).copy.toList.head?.any p = false := by
    have := startsWith_dropWhile (s := s) (pat := p)
    rwa [Slice.startsWith_bool_eq_head?] at this
  rw [String.toList_append] at h₁
  rw [← h₁]
  exact dropWhile_append_of_all h₂ h₃

theorem stringDropWhileP_eq (s : String) (p : Char → Bool) :
    (s.dropWhile p).copy = stringDropWhileP s p :=
  toList_ext (by simp [stringDropWhileP, (takeWhile_dropWhile_toList s p).1])

theorem stringTakeWhileP_eq (s : String) (p : Char → Bool) :
    (s.takeWhile p).copy = stringTakeWhileP s p :=
  toList_ext (by simp [stringTakeWhileP, (takeWhile_dropWhile_toList s p).2])

theorem stringDropWhileP_slice (s : Slice) (p : Char → Bool) :
    (s.dropWhile p).copy = stringDropWhileP s.copy p := by
  rw [← Slice.dropWhile_copy, stringDropWhileP_eq]

theorem stringTakeWhileP_slice (s : Slice) (p : Char → Bool) :
    (s.takeWhile p).copy = stringTakeWhileP s.copy p := by
  rw [← Slice.takeWhile_copy, stringTakeWhileP_eq]

/-! ## `takeEndWhile`, `dropEndWhile` with a predicate -/

theorem takeEndWhile_dropEndWhile_toList (s : String) (p : Char → Bool) :
    (s.toList.reverse.dropWhile p).reverse = (s.dropEndWhile p).copy.toList ∧
      (s.toList.reverse.takeWhile p).reverse = (s.takeEndWhile p).copy.toList := by
  have h₁ := congrArg String.toList (dropEndWhile_append_takeEndWhile (s := s) (pat := p))
  have h₂ : (s.takeEndWhile p).copy.toList.reverse.all p = true := by
    have := revAll_takeEndWhile (s := s) (pat := p)
    rwa [Slice.revAll_bool_eq, ← List.all_reverse] at this
  have h₃ : (s.dropEndWhile p).copy.toList.reverse.head?.any p = false := by
    have := endsWith_dropEndWhile (s := s) (pat := p)
    rwa [Slice.endsWith_bool_eq_getLast?, ← List.head?_reverse] at this
  rw [String.toList_append] at h₁
  rw [← h₁, List.reverse_append]
  have := dropWhile_append_of_all h₂ h₃
  rw [this.1, this.2]
  simp

theorem stringDropEndWhileP_eq (s : String) (p : Char → Bool) :
    (s.dropEndWhile p).copy = stringDropEndWhileP s p :=
  toList_ext (by simp [stringDropEndWhileP, (takeEndWhile_dropEndWhile_toList s p).1])

theorem stringDropEndWhileP_slice (s : Slice) (p : Char → Bool) :
    (s.dropEndWhile p).copy = stringDropEndWhileP s.copy p := by
  rw [← Slice.dropEndWhile_copy, stringDropEndWhileP_eq]

/-! ## `dropPrefix?`, `dropSuffix?`, `dropPrefix`, `dropSuffix`, `startsWith`,
`endsWith` with a predicate -/

theorem stringDropPrefix?P_slice (s : Slice) (p : Char → Bool) :
    (s.dropPrefix? p).map Slice.copy = stringDropPrefix?P s.copy p := by
  cases h : s.dropPrefix? p with
  | none =>
    rw [Slice.dropPrefix?_eq_none_iff, Slice.startsWith_bool_eq_head?] at h
    unfold stringDropPrefix?P
    split <;> simp_all
  | some r =>
    obtain ⟨c, hs, hc⟩ := Slice.eq_append_of_dropPrefix?_bool_eq_some h
    simp [stringDropPrefix?P, hs, String.toList_append, hc]

/-! ## A `Char` pattern is the predicate `(· == c)` -/

theorem stringDropPrefix?C_slice (s : Slice) (c : Char) :
    (s.dropPrefix? c).map Slice.copy = stringDropPrefix?C s.copy c := by
  rw [Slice.dropPrefix?_char_eq_dropPrefix?_beq]; exact stringDropPrefix?P_slice s _

/-! ## `trimAscii`, `trimAsciiStart`, `trimAsciiEnd` -/

theorem stringTrimAsciiStart_slice (s : Slice) :
    s.trimAsciiStart.copy = stringTrimAsciiStart s.copy :=
  stringDropWhileP_slice s _

theorem stringTrimAsciiStart_eq (s : String) :
    s.trimAsciiStart.copy = stringTrimAsciiStart s := by
  show s.toSlice.trimAsciiStart.copy = _; rw [stringTrimAsciiStart_slice, copy_toSlice]

theorem stringTrimAsciiEnd_slice (s : Slice) :
    s.trimAsciiEnd.copy = stringTrimAsciiEnd s.copy :=
  stringDropEndWhileP_slice s _

theorem stringTrimAsciiEnd_eq (s : String) :
    s.trimAsciiEnd.copy = stringTrimAsciiEnd s := by
  show s.toSlice.trimAsciiEnd.copy = _; rw [stringTrimAsciiEnd_slice, copy_toSlice]

theorem stringTrimAscii_slice (s : Slice) :
    s.trimAscii.copy = stringTrimAscii s.copy := by
  show s.trimAsciiStart.trimAsciiEnd.copy = _
  rw [stringTrimAsciiEnd_slice, stringTrimAsciiStart_slice]; rfl

/-! ## `split` with a predicate or a `Char` (through `toList`) -/

theorem splitFrom_false (p : Char → Bool) :
    ∀ (l cur : List Char) (acc : List String),
      splitFrom p false l cur acc = acc.reverse ++ (l.splitOnPPrepend p cur).map String.ofList
  | [], cur, acc => by simp [splitFrom]
  | c :: cs, cur, acc => by
    by_cases h : p c
    · simp [splitFrom, h, splitFrom_false p cs, List.splitOnPPrepend_cons_pos h]
    · simp [splitFrom, h, splitFrom_false p cs, List.splitOnPPrepend_cons_neg (by simpa using h)]

theorem stringSplitP_eq (s : String) (p : Char → Bool) :
    (s.split p).toList.map Slice.copy = stringSplitP s p := by
  rw [toList_split_bool, stringSplitP, splitFrom_false]; simp

theorem stringSplitC_eq (s : String) (c : Char) :
    (s.split c).toList.map Slice.copy = stringSplitC s c := by
  rw [toList_split_char, List.splitOn_eq_splitOnP, stringSplitC, stringSplitP, splitFrom_false]
  simp

/-! ## `isNat`, `toNat?`, `isInt`, `toInt?` -/

/-- `String.Slice.isNat`'s loop, over a list and from any state. -/
def isNatLoop (l : List Char) (b : Bool) : Bool := Id.run do
  let mut lastWasDigit := b
  for c in l do
    if c = '_' then
      if !lastWasDigit then
        return false
      lastWasDigit := false
    else if c.isDigit then
      lastWasDigit := true
    else
      return false
  return lastWasDigit

theorem isNatLoop_eq (l : List Char) (b : Bool) : isNatLoop l b = stringIsNat.go l b := by
  induction l generalizing b with
  | nil => simp [isNatLoop, stringIsNat.go]
  | cons c cs ih =>
    rw [stringIsNat.go, ← ih]
    unfold isNatLoop
    simp only [List.forIn_cons]
    by_cases h₁ : c = '_'
    · cases b <;> simp [h₁]
    · by_cases h₂ : c.isDigit
      · simp only [h₁, h₂, ↓reduceIte, pure_bind]; rw [← ih]; rfl
      · simp [h₁, h₂]

theorem stringIsNat_slice (s : Slice) : s.isNat = stringIsNat s.copy := by
  have : s.isNat = isNatLoop s.copy.toList false := by
    unfold Slice.isNat isNatLoop
    dsimp only
    rw [Slice.forIn_eq_forIn_toList]
  rw [this, isNatLoop_eq]; rfl

theorem stringToNat?_slice (s : Slice) : s.toNat? = stringToNat? s.copy := by
  unfold Slice.toNat? stringToNat?
  rw [Slice.foldl_eq_foldl_toList, stringIsNat_slice]

theorem stringToNat?_eq (s : String) : s.toNat? = stringToNat? s := by
  show s.toSlice.toNat? = _; rw [stringToNat?_slice, copy_toSlice]

theorem stringToInt?_slice (s : Slice) : s.toInt? = stringToInt? s.copy := by
  have h := stringDropPrefix?C_slice s '-'
  unfold stringDropPrefix?C stringDropPrefix?P at h
  unfold Slice.toInt? stringToInt?
  revert h
  generalize s.dropPrefix? '-' = o
  cases o <;> cases s.copy.toList <;> simp_all [stringToNat?_slice]
  all_goals intros
  all_goals (cases stringToNat? _ <;> simp [Int.negOfNat_eq])

theorem stringToInt?_eq (s : String) : s.toInt? = stringToInt? s := by
  show s.toSlice.toInt? = _; rw [stringToInt?_slice, copy_toSlice]

end Leanto.Impl.Proofs
