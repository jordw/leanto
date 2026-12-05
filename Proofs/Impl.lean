import Leanto.Impl

/-!
# Proofs: `Leanto.Impl` agrees with Lean's library

Lower redirects some library functions to the definitions in
`Leanto.Impl` (Leanto/Impl.lean): `String.compare`, `String.toNat?`,
`String.take`, `String.dropWhile`, … . Each theorem here states that a
definition there is the library function it replaces, for every argument:
for a function on `String.Slice` (which leanto represents by its contents),
both the `String` form and the `Slice` form, with `Slice.copy` on the
slices.

A pattern argument comes in three kinds (`…P` a `Char → Bool` predicate,
`…C` a `Char`, `…S` a `String`); Lower picks the definition by the
pattern's type.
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

/-! ## Comparison -/

theorem stringCompare_eq (a b : String) : stringCompare a b = compare a b := by
  unfold stringCompare
  cases h : compare a b
  · simp [(Std.compare_eq_lt).1 h]
  · have := Std.compare_eq_eq_iff_eq.1 h
    subst this
    simp [Std.lt_irrefl]
  · have h' := (Std.compare_eq_gt).1 h
    have : ¬ a < b := Std.not_gt_of_lt h'
    have : a ≠ b := fun e => by subst e; exact Std.lt_irrefl h'
    simp_all

theorem stringCompare_eq_compare (a b : String) : stringCompare a b = a.compare b :=
  stringCompare_eq a b

/-! ## Prefixes and suffixes (`startsWith`, `endsWith`, `isPrefixOf`) -/

theorem stringStartsWith_slice (s : Slice) (pat : String) :
    s.startsWith pat = stringStartsWith s.copy pat := by
  rw [Bool.eq_iff_iff, Slice.startsWith_string_iff, stringStartsWith, List.isPrefixOf_iff_prefix]

theorem stringStartsWith_eq (s pat : String) : s.startsWith pat = stringStartsWith s pat := by
  rw [← startsWith_toSlice, stringStartsWith_slice, copy_toSlice]

theorem stringStartsWith_isPrefixOf (pat s : String) : pat.isPrefixOf s = stringStartsWith s pat :=
  stringStartsWith_eq s pat

theorem stringStartsWith_slice_slice (s pat : Slice) :
    s.startsWith pat = stringStartsWith s.copy pat.copy := by
  rw [Bool.eq_iff_iff, Slice.startsWith_slice_iff, stringStartsWith, List.isPrefixOf_iff_prefix]

theorem stringEndsWith_slice (s : Slice) (pat : String) :
    s.endsWith pat = stringEndsWith s.copy pat := by
  rw [Bool.eq_iff_iff, Slice.endsWith_string_iff, stringEndsWith, List.isPrefixOf_iff_prefix,
    List.reverse_prefix]

theorem stringEndsWith_eq (s pat : String) : s.endsWith pat = stringEndsWith s pat := by
  rw [← endsWith_toSlice, stringEndsWith_slice, copy_toSlice]

theorem stringEndsWith_slice_slice (s pat : Slice) :
    s.endsWith pat = stringEndsWith s.copy pat.copy := by
  rw [Bool.eq_iff_iff, Slice.endsWith_slice_iff, stringEndsWith, List.isPrefixOf_iff_prefix,
    List.reverse_prefix]

theorem stringStartsWithChar_slice (s : Slice) (c : Char) :
    s.startsWith c = stringStartsWithChar s.copy c := by
  rw [Slice.startsWith_char_eq_head?, stringStartsWithChar]

theorem stringStartsWithChar_eq (s : String) (c : Char) :
    s.startsWith c = stringStartsWithChar s c := by
  rw [← startsWith_toSlice, stringStartsWithChar_slice, copy_toSlice]

theorem stringEndsWithChar_slice (s : Slice) (c : Char) :
    s.endsWith c = stringEndsWithChar s.copy c := by
  rw [Slice.endsWith_char_eq_getLast?, stringEndsWithChar]

theorem stringEndsWithChar_eq (s : String) (c : Char) :
    s.endsWith c = stringEndsWithChar s c := by
  rw [← endsWith_toSlice, stringEndsWithChar_slice, copy_toSlice]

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

theorem stringTakeEndWhileP_eq (s : String) (p : Char → Bool) :
    (s.takeEndWhile p).copy = stringTakeEndWhileP s p :=
  toList_ext (by simp [stringTakeEndWhileP, (takeEndWhile_dropEndWhile_toList s p).2])

theorem stringDropEndWhileP_slice (s : Slice) (p : Char → Bool) :
    (s.dropEndWhile p).copy = stringDropEndWhileP s.copy p := by
  rw [← Slice.dropEndWhile_copy, stringDropEndWhileP_eq]

theorem stringTakeEndWhileP_slice (s : Slice) (p : Char → Bool) :
    (s.takeEndWhile p).copy = stringTakeEndWhileP s.copy p := by
  rw [← Slice.takeEndWhile_copy, stringTakeEndWhileP_eq]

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

theorem stringDropPrefix?P_eq (s : String) (p : Char → Bool) :
    (s.dropPrefix? p).map Slice.copy = stringDropPrefix?P s p := by
  rw [← dropPrefix?_toSlice, stringDropPrefix?P_slice, copy_toSlice]

theorem stringDropSuffix?P_slice (s : Slice) (p : Char → Bool) :
    (s.dropSuffix? p).map Slice.copy = stringDropSuffix?P s.copy p := by
  cases h : s.dropSuffix? p with
  | none =>
    rw [Slice.dropSuffix?_eq_none_iff, Slice.endsWith_bool_eq_getLast?,
      ← List.head?_reverse] at h
    unfold stringDropSuffix?P
    split <;> simp_all
  | some r =>
    obtain ⟨c, hs, hc⟩ := Slice.eq_append_of_dropSuffix?_bool_eq_some h
    simp [stringDropSuffix?P, hs, hc]

theorem stringDropSuffix?P_eq (s : String) (p : Char → Bool) :
    (s.dropSuffix? p).map Slice.copy = stringDropSuffix?P s p := by
  rw [← dropSuffix?_toSlice, stringDropSuffix?P_slice, copy_toSlice]

theorem stringStartsWithP_slice (s : Slice) (p : Char → Bool) :
    s.startsWith p = stringStartsWithP s.copy p := by
  rw [Slice.startsWith_bool_eq_head?, stringStartsWithP, stringDropPrefix?P]
  generalize s.copy.toList = l
  cases l with
  | nil => rfl
  | cons c cs => cases h : p c <;> simp [h]

theorem stringStartsWithP_eq (s : String) (p : Char → Bool) :
    s.startsWith p = stringStartsWithP s p := by
  rw [← startsWith_toSlice, stringStartsWithP_slice, copy_toSlice]

theorem stringEndsWithP_slice (s : Slice) (p : Char → Bool) :
    s.endsWith p = stringEndsWithP s.copy p := by
  rw [Slice.endsWith_bool_eq_getLast?, ← List.head?_reverse, stringEndsWithP, stringDropSuffix?P]
  generalize s.copy.toList.reverse = l
  cases l with
  | nil => rfl
  | cons c cs => cases h : p c <;> simp [h]

theorem stringEndsWithP_eq (s : String) (p : Char → Bool) :
    s.endsWith p = stringEndsWithP s p := by
  rw [← endsWith_toSlice, stringEndsWithP_slice, copy_toSlice]

theorem stringDropPrefixP_slice (s : Slice) (p : Char → Bool) :
    (s.dropPrefix p).copy = stringDropPrefixP s.copy p := by
  rw [stringDropPrefixP, ← stringDropPrefix?P_slice, Slice.dropPrefix]
  cases s.dropPrefix? p <;> rfl

theorem stringDropPrefixP_eq (s : String) (p : Char → Bool) :
    (s.dropPrefix p).copy = stringDropPrefixP s p := by
  show (s.toSlice.dropPrefix p).copy = _
  rw [stringDropPrefixP_slice, copy_toSlice]

theorem stringDropSuffixP_slice (s : Slice) (p : Char → Bool) :
    (s.dropSuffix p).copy = stringDropSuffixP s.copy p := by
  rw [stringDropSuffixP, ← stringDropSuffix?P_slice, Slice.dropSuffix]
  cases s.dropSuffix? p <;> rfl

theorem stringDropSuffixP_eq (s : String) (p : Char → Bool) :
    (s.dropSuffix p).copy = stringDropSuffixP s p := by
  show (s.toSlice.dropSuffix p).copy = _
  rw [stringDropSuffixP_slice, copy_toSlice]

/-! ## `contains`, `any`, `all` with a predicate -/

theorem stringContainsP_slice (s : Slice) (p : Char → Bool) :
    s.contains p = stringContainsP s.copy p := Slice.contains_bool_eq

theorem stringContainsP_eq (s : String) (p : Char → Bool) :
    s.contains p = stringContainsP s p := contains_bool_eq

theorem stringAllP_slice (s : Slice) (p : Char → Bool) :
    s.all p = stringAllP s.copy p := Slice.all_bool_eq

theorem stringAllP_eq (s : String) (p : Char → Bool) :
    s.all p = stringAllP s p := all_bool_eq

/-! ## A `Char` pattern is the predicate `(· == c)` -/

theorem stringTakeWhileC_slice (s : Slice) (c : Char) :
    (s.takeWhile c).copy = stringTakeWhileC s.copy c := by
  rw [Slice.takeWhile_char_eq_takeWhile_beq]; exact stringTakeWhileP_slice s _

theorem stringTakeWhileC_eq (s : String) (c : Char) :
    (s.takeWhile c).copy = stringTakeWhileC s c := by
  show (s.toSlice.takeWhile c).copy = _; rw [stringTakeWhileC_slice, copy_toSlice]

theorem stringDropWhileC_slice (s : Slice) (c : Char) :
    (s.dropWhile c).copy = stringDropWhileC s.copy c := by
  rw [Slice.dropWhile_char_eq_dropWhile_beq]; exact stringDropWhileP_slice s _

theorem stringDropWhileC_eq (s : String) (c : Char) :
    (s.dropWhile c).copy = stringDropWhileC s c := by
  show (s.toSlice.dropWhile c).copy = _; rw [stringDropWhileC_slice, copy_toSlice]

theorem stringTakeEndWhileC_slice (s : Slice) (c : Char) :
    (s.takeEndWhile c).copy = stringTakeEndWhileC s.copy c := by
  rw [Slice.takeEndWhile_char_eq_takeEndWhile_beq]; exact stringTakeEndWhileP_slice s _

theorem stringTakeEndWhileC_eq (s : String) (c : Char) :
    (s.takeEndWhile c).copy = stringTakeEndWhileC s c := by
  show (s.toSlice.takeEndWhile c).copy = _; rw [stringTakeEndWhileC_slice, copy_toSlice]

theorem stringDropEndWhileC_slice (s : Slice) (c : Char) :
    (s.dropEndWhile c).copy = stringDropEndWhileC s.copy c := by
  rw [Slice.dropEndWhile_char_eq_dropEndWhile_beq]; exact stringDropEndWhileP_slice s _

theorem stringDropEndWhileC_eq (s : String) (c : Char) :
    (s.dropEndWhile c).copy = stringDropEndWhileC s c := by
  show (s.toSlice.dropEndWhile c).copy = _; rw [stringDropEndWhileC_slice, copy_toSlice]

theorem stringDropPrefix?C_slice (s : Slice) (c : Char) :
    (s.dropPrefix? c).map Slice.copy = stringDropPrefix?C s.copy c := by
  rw [Slice.dropPrefix?_char_eq_dropPrefix?_beq]; exact stringDropPrefix?P_slice s _

theorem stringDropPrefix?C_eq (s : String) (c : Char) :
    (s.dropPrefix? c).map Slice.copy = stringDropPrefix?C s c := by
  show (s.toSlice.dropPrefix? c).map Slice.copy = _; rw [stringDropPrefix?C_slice, copy_toSlice]

theorem stringDropSuffix?C_slice (s : Slice) (c : Char) :
    (s.dropSuffix? c).map Slice.copy = stringDropSuffix?C s.copy c := by
  rw [Slice.dropSuffix?_char_eq_dropSuffix?_beq]; exact stringDropSuffix?P_slice s _

theorem stringDropSuffix?C_eq (s : String) (c : Char) :
    (s.dropSuffix? c).map Slice.copy = stringDropSuffix?C s c := by
  show (s.toSlice.dropSuffix? c).map Slice.copy = _; rw [stringDropSuffix?C_slice, copy_toSlice]

theorem stringDropPrefixC_slice (s : Slice) (c : Char) :
    (s.dropPrefix c).copy = stringDropPrefixC s.copy c := by
  rw [Slice.dropPrefix_char_eq_dropPrefix_beq]; exact stringDropPrefixP_slice s _

theorem stringDropPrefixC_eq (s : String) (c : Char) :
    (s.dropPrefix c).copy = stringDropPrefixC s c := by
  show (s.toSlice.dropPrefix c).copy = _; rw [stringDropPrefixC_slice, copy_toSlice]

theorem stringDropSuffixC_slice (s : Slice) (c : Char) :
    (s.dropSuffix c).copy = stringDropSuffixC s.copy c := by
  rw [Slice.dropSuffix_char_eq_dropSuffix_beq]; exact stringDropSuffixP_slice s _

theorem stringDropSuffixC_eq (s : String) (c : Char) :
    (s.dropSuffix c).copy = stringDropSuffixC s c := by
  show (s.toSlice.dropSuffix c).copy = _; rw [stringDropSuffixC_slice, copy_toSlice]

theorem stringContainsC_slice (s : Slice) (c : Char) :
    s.contains c = stringContainsC s.copy c := by
  rw [Slice.contains_char_eq_contains_beq]; exact stringContainsP_slice s _

theorem stringContainsC_eq (s : String) (c : Char) :
    s.contains c = stringContainsC s c := by
  rw [contains_char_eq_contains_beq]; exact stringContainsP_eq s _

theorem stringAllC_slice (s : Slice) (c : Char) :
    s.all c = stringAllC s.copy c := by
  rw [Slice.all_char_eq_all_beq]; exact stringAllP_slice s _

theorem stringAllC_eq (s : String) (c : Char) :
    s.all c = stringAllC s c := by
  show s.toSlice.all c = _; rw [stringAllC_slice, copy_toSlice]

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

theorem stringTrimAscii_eq (s : String) :
    s.trimAscii.copy = stringTrimAscii s := by
  show s.toSlice.trimAscii.copy = _; rw [stringTrimAscii_slice, copy_toSlice]

/-! ## `split` with a predicate or a `Char` (through `toList`) -/

theorem splitFrom_false (p : Char → Bool) :
    ∀ (l cur : List Char) (acc : List String),
      splitFrom p false l cur acc = acc.reverse ++ (l.splitOnPPrepend p cur).map String.ofList
  | [], cur, acc => by simp [splitFrom]
  | c :: cs, cur, acc => by
    by_cases h : p c
    · simp [splitFrom, h, splitFrom_false p cs, List.splitOnPPrepend_cons_pos h]
    · simp [splitFrom, h, splitFrom_false p cs, List.splitOnPPrepend_cons_neg (by simpa using h)]

theorem stringSplitP_slice (s : Slice) (p : Char → Bool) :
    (s.split p).toList.map Slice.copy = stringSplitP s.copy p := by
  rw [Slice.toList_split_bool, stringSplitP, splitFrom_false]; simp

theorem stringSplitP_eq (s : String) (p : Char → Bool) :
    (s.split p).toList.map Slice.copy = stringSplitP s p := by
  rw [toList_split_bool, stringSplitP, splitFrom_false]; simp

theorem stringSplitC_slice (s : Slice) (c : Char) :
    (s.split c).toList.map Slice.copy = stringSplitC s.copy c := by
  rw [Slice.toList_split_char, List.splitOn_eq_splitOnP, stringSplitC, stringSplitP, splitFrom_false]
  simp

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

theorem stringIsNat_eq (s : String) : s.isNat = stringIsNat s := by
  show s.toSlice.isNat = _; rw [stringIsNat_slice, copy_toSlice]

theorem stringToNat?_slice (s : Slice) : s.toNat? = stringToNat? s.copy := by
  unfold Slice.toNat? stringToNat?
  rw [Slice.foldl_eq_foldl_toList, stringIsNat_slice]

theorem stringToNat?_eq (s : String) : s.toNat? = stringToNat? s := by
  show s.toSlice.toNat? = _; rw [stringToNat?_slice, copy_toSlice]

theorem stringIsInt_slice (s : Slice) : s.isInt = stringIsInt s.copy := by
  have h := stringDropPrefix?C_slice s '-'
  unfold stringDropPrefix?C stringDropPrefix?P at h
  unfold Slice.isInt stringIsInt
  revert h
  generalize s.dropPrefix? '-' = o
  cases o <;> cases s.copy.toList <;> simp_all [stringIsNat_slice]

theorem stringIsInt_eq (s : String) : s.isInt = stringIsInt s := by
  show s.toSlice.isInt = _; rw [stringIsInt_slice, copy_toSlice]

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

/-! ## `dropPrefix?`, `dropSuffix?`, `dropPrefix`, `dropSuffix` with a string -/

theorem stringDropPrefix?S_slice (s : Slice) (pat : String) :
    (s.dropPrefix? pat).map Slice.copy = stringDropPrefix?S s.copy pat := by
  cases h : s.dropPrefix? pat with
  | none =>
    rw [Slice.dropPrefix?_eq_none_iff, stringStartsWith_slice] at h
    simp [stringDropPrefix?S, h]
  | some r =>
    have hs := Slice.eq_append_of_dropPrefix?_string_eq_some h
    have : stringStartsWith s.copy pat = true := by
      simp [stringStartsWith, hs, String.toList_append]
    rw [hs] at this ⊢
    simp [stringDropPrefix?S, this, String.toList_append, ← length_toList]

theorem stringDropPrefix?S_eq (s pat : String) :
    (s.dropPrefix? pat).map Slice.copy = stringDropPrefix?S s pat := by
  show (s.toSlice.dropPrefix? pat).map Slice.copy = _; rw [stringDropPrefix?S_slice, copy_toSlice]

theorem stringDropSuffix?S_slice (s : Slice) (pat : String) :
    (s.dropSuffix? pat).map Slice.copy = stringDropSuffix?S s.copy pat := by
  cases h : s.dropSuffix? pat with
  | none =>
    rw [Slice.dropSuffix?_eq_none_iff, stringEndsWith_slice] at h
    simp [stringDropSuffix?S, h]
  | some r =>
    have hs := Slice.eq_append_of_dropSuffix?_string_eq_some h
    have : stringEndsWith s.copy pat = true := by
      simp [stringEndsWith, hs, String.toList_append]
    rw [hs] at this ⊢
    simp [stringDropSuffix?S, this, String.toList_append, ← length_toList]

theorem stringDropSuffix?S_eq (s pat : String) :
    (s.dropSuffix? pat).map Slice.copy = stringDropSuffix?S s pat := by
  show (s.toSlice.dropSuffix? pat).map Slice.copy = _; rw [stringDropSuffix?S_slice, copy_toSlice]

theorem stringDropPrefixS_slice (s : Slice) (pat : String) :
    (s.dropPrefix pat).copy = stringDropPrefixS s.copy pat := by
  rw [stringDropPrefixS, ← stringDropPrefix?S_slice, Slice.dropPrefix]
  cases s.dropPrefix? pat <;> rfl

theorem stringDropPrefixS_eq (s pat : String) :
    (s.dropPrefix pat).copy = stringDropPrefixS s pat := by
  show (s.toSlice.dropPrefix pat).copy = _; rw [stringDropPrefixS_slice, copy_toSlice]

theorem stringDropSuffixS_slice (s : Slice) (pat : String) :
    (s.dropSuffix pat).copy = stringDropSuffixS s.copy pat := by
  rw [stringDropSuffixS, ← stringDropSuffix?S_slice, Slice.dropSuffix]
  cases s.dropSuffix? pat <;> rfl

theorem stringDropSuffixS_eq (s pat : String) :
    (s.dropSuffix pat).copy = stringDropSuffixS s pat := by
  show (s.toSlice.dropSuffix pat).copy = _; rw [stringDropSuffixS_slice, copy_toSlice]

/-! ## Positions (`String.Pos.Raw`, `String.Pos`; a position is its byte offset)

The definitions in `Leanto.Impl` use Lean's own `Pos.Raw.get`, `Pos.Raw.isValid`
and `utf8ByteSize` (runtime primitives for leanto); these theorems relate them
to the byte-level `String.Pos` functions through the code points of the
string: a valid position is the UTF-8 size of a prefix (`charsSize`). -/

/-- The UTF-8 size of a list of code points. -/
def charsSize (l : List Char) : Nat := (l.map Char.utf8Size).sum

theorem utf8ByteSize_ofList (l : List Char) : (String.ofList l).utf8ByteSize = charsSize l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton, ih]
    simp [charsSize]

theorem utf8GetAux_of {p : Pos.Raw} :
    ∀ (l : List Char) (i : Pos.Raw) (k : Nat) (hk : k < l.length),
      p.byteIdx = i.byteIdx + charsSize (l.take k) →
      Pos.Raw.utf8GetAux? l i p = some l[k] ∧ Pos.Raw.utf8GetAux l i p = l[k]
  | [], _, _, hk, _ => absurd hk (by simp)
  | c :: cs, i, 0, _, hp => by
    have : i = p := Pos.Raw.ext (by simp_all [charsSize])
    simp [Pos.Raw.utf8GetAux?, Pos.Raw.utf8GetAux, this]
  | c :: cs, i, k + 1, hk, hp => by
    have hne : i ≠ p := fun h => by
      subst h; have := c.utf8Size_pos; simp [charsSize] at hp; omega
    have := utf8GetAux_of (p := p) cs (i + c) k (by simpa using hk)
      (by rw [Pos.Raw.byteIdx_add_char]
          simp only [charsSize, List.take_succ_cons, List.map_cons, List.sum_cons] at hp ⊢; omega)
    simpa [Pos.Raw.utf8GetAux?, Pos.Raw.utf8GetAux, hne] using this

theorem utf8GetAux_none {p : Pos.Raw} :
    ∀ (l : List Char) (i : Pos.Raw),
      (∀ k < l.length, p.byteIdx ≠ i.byteIdx + charsSize (l.take k)) →
      Pos.Raw.utf8GetAux? l i p = none ∧ Pos.Raw.utf8GetAux l i p = default
  | [], _, _ => by simp [Pos.Raw.utf8GetAux?, Pos.Raw.utf8GetAux]
  | c :: cs, i, h => by
    have hne : i ≠ p := fun e => h 0 (by simp) (by subst e; simp [charsSize])
    have := utf8GetAux_none (p := p) cs (i + c) (fun k hk e => h (k + 1) (by simpa using hk)
      (by rw [Pos.Raw.byteIdx_add_char] at e
          simp only [charsSize, List.take_succ_cons, List.map_cons, List.sum_cons] at e ⊢; omega))
    simpa [Pos.Raw.utf8GetAux?, Pos.Raw.utf8GetAux, hne] using this

theorem charsSize_take_lt (l : List Char) (k : Nat) (hk : k < l.length) : charsSize (l.take k) < charsSize l := by
  have h := congrArg charsSize (List.take_append_drop k l)
  have : 0 < charsSize (l.drop k) := by
    obtain ⟨c, cs, hc⟩ : ∃ c cs, l.drop k = c :: cs := by
      cases e : l.drop k with
      | nil => simp at e; omega
      | cons c cs => exact ⟨c, cs, rfl⟩
    rw [hc]; have := c.utf8Size_pos; simp [charsSize]; omega
  simp only [charsSize, List.map_append, List.sum_append] at h ⊢
  unfold charsSize at this
  omega

theorem valid_lt_iff (s : String) (p : Nat) :
    (p < s.utf8ByteSize ∧ (Pos.Raw.isValid s ⟨p⟩) = true) ↔
      ∃ k < s.toList.length, p = charsSize (s.toList.take k) := by
  rw [Pos.Raw.isValid_eq_true_iff, Pos.Raw.isValid_iff_exists_take_toList]
  simp only [utf8ByteSize_ofList]
  have hs : s.utf8ByteSize = charsSize s.toList := by
    rw [← utf8ByteSize_ofList, String.ofList_toList]
  constructor
  · rintro ⟨hlt, k, hk⟩
    refine ⟨k, ?_, hk⟩
    false_or_by_contra
    rw [List.take_of_length_le (by omega)] at hk
    omega
  · rintro ⟨k, hk, rfl⟩
    exact ⟨hs ▸ charsSize_take_lt _ _ hk, k, rfl⟩

theorem rawGet?_eq (s : String) (p : Pos.Raw) : rawGet? s p.byteIdx = p.get? s := by
  unfold rawGet?
  by_cases h : ∃ k < s.toList.length, p.byteIdx = charsSize (s.toList.take k)
  · obtain ⟨k, hk, hp⟩ := h
    have hc := (valid_lt_iff s p.byteIdx).2 ⟨k, hk, hp⟩
    have := utf8GetAux_of (p := p) s.toList 0 k hk (by simpa using hp)
    simp [hc, Pos.Raw.get?, Pos.Raw.get, this]
  · have hc : ¬ (p.byteIdx < s.utf8ByteSize ∧ (Pos.Raw.isValid s ⟨p.byteIdx⟩) = true) :=
      fun h' => h ((valid_lt_iff s _).1 h')
    have := utf8GetAux_none (p := p) s.toList 0 (fun k hk e => h ⟨k, hk, by simpa using e⟩)
    have hc' : (decide (p.byteIdx < s.utf8ByteSize) && Pos.Raw.isValid s ⟨p.byteIdx⟩) = false := by
      simpa using hc
    simp [hc', Pos.Raw.get?, this]

theorem rawGetBang_eq (s : String) (p : Pos.Raw) : rawGetBang s p.byteIdx = p.get! s := by
  unfold rawGetBang
  by_cases h : ∃ k < s.toList.length, p.byteIdx = charsSize (s.toList.take k)
  · obtain ⟨k, hk, hp⟩ := h
    have hc := (valid_lt_iff s p.byteIdx).2 ⟨k, hk, hp⟩
    have := utf8GetAux_of (p := p) s.toList 0 k hk (by simpa using hp)
    simp [hc, Pos.Raw.get!, Pos.Raw.get, this]
  · have hc : ¬ (p.byteIdx < s.utf8ByteSize ∧ (Pos.Raw.isValid s ⟨p.byteIdx⟩) = true) :=
      fun h' => h ((valid_lt_iff s _).1 h')
    have := utf8GetAux_none (p := p) s.toList 0 (fun k hk e => h ⟨k, hk, by simpa using e⟩)
    have hc' : (decide (p.byteIdx < s.utf8ByteSize) && Pos.Raw.isValid s ⟨p.byteIdx⟩) = false := by
      simpa using hc
    simp only [hc', Bool.false_eq_true, ↓reduceIte, Pos.Raw.get!, this]
    rfl

theorem rawNext_eq (s : String) (p : Pos.Raw) : rawNext s p.byteIdx = (p.next s).byteIdx := rfl

/-- The character at a valid position, through Lean's `Pos.Raw.get`. -/
theorem rawGet_offset (s : String) (p : s.Pos) (h : p ≠ s.endPos) :
    Pos.Raw.get s p.offset = p.get h := by
  have sp := p.splits
  obtain ⟨t, ht⟩ := sp.exists_eq_singleton_append h
  have hl : s.toList = (s.sliceTo p).copy.toList ++ p.get h :: t.toList := by
    rw [congrArg String.toList sp.eq_append, ht]; simp [String.toList_append]
  have hk : (s.sliceTo p).copy.toList.length < s.toList.length := by rw [hl]; simp
  have := utf8GetAux_of (p := p.offset) s.toList 0 _ hk (by
    rw [sp.offset_eq_rawEndPos, byteIdx_rawEndPos, hl, List.take_left',
      ← utf8ByteSize_ofList, String.ofList_toList]; simp; rfl)
  rw [Pos.Raw.get, this.2]
  simp [hl]

theorem eq_endPos_iff (s : String) (p : s.Pos) : p = s.endPos ↔ p.offset.byteIdx = s.utf8ByteSize := by
  rw [Pos.ext_iff, Pos.Raw.ext_iff, offset_endPos, byteIdx_rawEndPos]

theorem posGet?_eq (s : String) (p : s.Pos) : posGet? s p.offset.byteIdx = p.get? := by
  unfold posGet?
  by_cases h : p = s.endPos
  · simp [Pos.get?, Slice.Pos.get?, h]
  · have h' : ¬ p.offset.byteIdx = s.utf8ByteSize := fun e => h ((eq_endPos_iff s p).2 e)
    simp [h', Pos.get?, Slice.Pos.get?, h, ← rawGet_offset s p h]

theorem posGetBang_eq (s : String) (p : s.Pos) : posGetBang s p.offset.byteIdx = p.get! := by
  unfold posGetBang
  by_cases h : p = s.endPos
  · have := (eq_endPos_iff s p).1 h
    simp only [this, ↓reduceIte, Pos.get!, Slice.Pos.get!]
    simp [h]; rfl
  · have h' : ¬ p.offset.byteIdx = s.utf8ByteSize := fun e => h ((eq_endPos_iff s p).2 e)
    simp [h', Pos.get!, Slice.Pos.get!, h, ← rawGet_offset s p h]

theorem rawNext_offset (s : String) (p : s.Pos) (h : p ≠ s.endPos) :
    rawNext s p.offset.byteIdx = (p.next h).offset.byteIdx := by
  rw [Pos.byteIdx_offset_next, ← rawGet_offset s p h]; rfl

theorem posNext?_eq (s : String) (p : s.Pos) :
    posNext? s p.offset.byteIdx = p.next?.map (·.offset.byteIdx) := by
  unfold posNext?
  by_cases h : p = s.endPos
  · simp [Pos.next?, Slice.Pos.next?, h]
  · have h' : ¬ p.offset.byteIdx = s.utf8ByteSize := fun e => h ((eq_endPos_iff s p).2 e)
    simp [h', Pos.next?, Slice.Pos.next?, h, rawNext_offset s p h]

theorem posNextBang_eq (s : String) (p : s.Pos) :
    posNextBang s p.offset.byteIdx = p.next!.offset.byteIdx := by
  unfold posNextBang
  by_cases h : p = s.endPos
  · have := (eq_endPos_iff s p).1 h
    simp only [this, ↓reduceIte, Pos.next!, Slice.Pos.next!]
    simp [h]; rfl
  · have h' : ¬ p.offset.byteIdx = s.utf8ByteSize := fun e => h ((eq_endPos_iff s p).2 e)
    simp [h', Pos.next!, Slice.Pos.next!, h, rawNext_offset s p h]

theorem pos?_eq (s : String) (p : Nat) : Leanto.Impl.pos? s p = (s.pos? ⟨p⟩).map (·.offset.byteIdx) := by
  unfold Leanto.Impl.pos?
  by_cases h : (⟨p⟩ : Pos.Raw).IsValid s
  · simp [h, String.pos?, Slice.pos?]
  · simp [h, String.pos?, Slice.pos?]

theorem posBang_eq (s : String) (p : Nat) : posBang s p = (s.pos! ⟨p⟩).offset.byteIdx := by
  unfold posBang
  by_cases h : (⟨p⟩ : Pos.Raw).IsValid s
  · simp [h, String.pos!, Slice.pos!]
  · simp only [String.pos!, Slice.pos!]
    simp [h]; rfl

/-! ### `sliceFrom`, `sliceTo`: `Pos.Raw.extract` over the code points -/

theorem charsSize_pos {l : List Char} (h : l ≠ []) : 0 < charsSize l := by
  cases l with
  | nil => exact absurd rfl h
  | cons c cs => have := c.utf8Size_pos; simp [charsSize]; omega

theorem extract_go₂ {e : Pos.Raw} :
    ∀ (B C : List Char) (i : Pos.Raw), e.byteIdx = i.byteIdx + charsSize B →
      Pos.Raw.extract.go₂ (B ++ C) i e = B
  | [], [], _, _ => by simp [Pos.Raw.extract.go₂]
  | [], c :: cs, i, h => by
    have : i = e := Pos.Raw.ext (by simp_all [charsSize])
    simp [Pos.Raw.extract.go₂, this]
  | c :: B, C, i, h => by
    have hne : i ≠ e := fun h' => by
      subst h'; have := c.utf8Size_pos; simp [charsSize] at h; omega
    have := extract_go₂ (e := e) B C (i + c) (by
      rw [Pos.Raw.byteIdx_add_char]; simp only [charsSize, List.map_cons, List.sum_cons] at h ⊢; omega)
    simp [Pos.Raw.extract.go₂, hne, this]

theorem extract_go₁ {b e : Pos.Raw} :
    ∀ (A R : List Char) (i : Pos.Raw), b.byteIdx = i.byteIdx + charsSize A →
      Pos.Raw.extract.go₁ (A ++ R) i b e = Pos.Raw.extract.go₂ R b e
  | [], [], _, _ => by simp [Pos.Raw.extract.go₁, Pos.Raw.extract.go₂]
  | [], c :: cs, i, h => by
    have : i = b := Pos.Raw.ext (by simp_all [charsSize])
    simp [Pos.Raw.extract.go₁, this]
  | c :: A, R, i, h => by
    have hne : i ≠ b := fun h' => by
      subst h'; have := c.utf8Size_pos; simp [charsSize] at h; omega
    have := extract_go₁ (b := b) (e := e) A R (i + c) (by
      rw [Pos.Raw.byteIdx_add_char]; simp only [charsSize, List.map_cons, List.sum_cons] at h ⊢; omega)
    simp [Pos.Raw.extract.go₁, hne, this]

/-- `Pos.Raw.extract` on a string made of `A ++ B ++ C`, from the end of `A`
to the end of `B`, is `B`. -/
theorem rawExtract_lists (s : String) (A B C : List Char) (h : s.toList = A ++ B ++ C) :
    Pos.Raw.extract s ⟨charsSize A⟩ ⟨charsSize A + charsSize B⟩ = String.ofList B := by
  simp only [Pos.Raw.extract]
  by_cases hB : B = []
  · subst hB; simp [charsSize]
  · have := charsSize_pos hB
    simp only [ge_iff_le, show ¬ (charsSize A + charsSize B ≤ charsSize A) by omega, ↓reduceIte]
    rw [h, List.append_assoc, extract_go₁ A (B ++ C) 0 (by simp), extract_go₂ B C _ (by simp)]

theorem charsSize_toList (t : String) : charsSize t.toList = t.utf8ByteSize := by
  rw [← utf8ByteSize_ofList, String.ofList_toList]

theorem sliceFrom_eq (s : String) (p : s.Pos) :
    Leanto.Impl.sliceFrom s p.offset.byteIdx = (s.sliceFrom p).copy := by
  have sp := p.splits
  have hl : s.toList = (s.sliceTo p).copy.toList ++ (s.sliceFrom p).copy.toList ++ [] := by
    have := congrArg String.toList sp.eq_append
    rw [String.toList_append] at this
    simpa using this
  have := rawExtract_lists s _ _ _ hl
  rw [charsSize_toList, charsSize_toList, String.ofList_toList] at this
  rw [Leanto.Impl.sliceFrom, Leanto.Impl.extract, ← this, sp.offset_eq_rawEndPos, byteIdx_rawEndPos]
  congr
  exact (congrArg String.utf8ByteSize sp.eq_append).trans String.utf8ByteSize_append

theorem sliceTo_eq (s : String) (p : s.Pos) :
    Leanto.Impl.sliceTo s p.offset.byteIdx = (s.sliceTo p).copy := by
  have sp := p.splits
  have hl : s.toList = [] ++ (s.sliceTo p).copy.toList ++ (s.sliceFrom p).copy.toList := by
    have := congrArg String.toList sp.eq_append
    rw [String.toList_append] at this
    simpa using this
  have := rawExtract_lists s _ _ _ hl
  rw [charsSize_toList, String.ofList_toList] at this
  rw [Leanto.Impl.sliceTo, Leanto.Impl.extract, ← this, sp.offset_eq_rawEndPos, byteIdx_rawEndPos]
  simp [charsSize]

end Leanto.Impl.Proofs
