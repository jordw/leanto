import Leanto.Core.Lib
import Leanto.ImplProofs
import Leanto.Core.StringSplit
/-!
# Lean's string functions as loops over characters

`startsWith`, `splitOn`, `trimAscii`, `toNat?` and the like are translated as ordinary Lean over
`s.toList`: nothing here is an operation. Each equation states that the loop is Lean's own function, for every
string. A `String.Slice` is its contents: a slice is only ever read through `copy`, so it needs no value of its own.
-/
namespace Leanto.Core.Str
open String Leanto.Impl Leanto.Impl.Proofs

/-! ## The loops -/

/-- Whether the second list starts with the first. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then isPrefix as bs else false

/-- Whether `p` is somewhere in the list. -/
def isInfix (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => if isPrefix p (c :: cs) then true else isInfix p cs

/-- The parts between the `sep`s: `part` is what the current one has so far, `parts` those before it (both the last
one first), and `skip` characters belong to a `sep` already found. -/
def splitGo (sep : List Char) (parts : List String) (part : List Char) (skip : Nat) : List Char → List String
  | [] => (String.ofList part.reverse :: parts).reverse
  | c :: cs =>
    if skip = 0 then
      if isPrefix sep (c :: cs) then splitGo sep (String.ofList part.reverse :: parts) [] (sep.length - 1) cs
      else splitGo sep parts (c :: part) 0 cs
    else splitGo sep parts part (skip - 1) cs

/-- `String.splitOn`. -/
def splitOn (s sep : String) : List String := if sep = "" then [s] else splitGo sep.toList [] [] 0 s.toList

/-- Neighbours joined, after the parts in `out`, last first. -/
def joinPairs (sep : String) (out : List String) (xs : List String) : List String :=
  match xs with
  | [] => out.reverse
  | x :: xs => match xs with
    | [] => (x :: out).reverse
    | y :: xs => joinPairs sep ((x ++ sep ++ y) :: out) xs

def joinEach (sep acc : String) : List String → String
  | [] => acc
  | x :: xs => joinEach sep (acc ++ sep ++ x) xs

/-- The parts joined, a pair at a time, so that a long result is copied few times. Each round halves
them: `rounds` has at least as many elements as there are rounds. -/
def joinGo (sep : String) (rounds xs : List String) : String :=
  match xs with
  | [] => ""
  | [x] => x
  | [x, y] => x ++ sep ++ y
  | [x, y, z] => x ++ sep ++ y ++ sep ++ z
  | x :: more => match rounds with
    | [] => joinEach sep x more
    | _ :: rounds => joinGo sep rounds (joinPairs sep [] xs)

/-- `String.intercalate`. -/
def intercalate (sep : String) (xs : List String) : String := joinGo sep xs xs

/-- The list from the first element on that isn't a space. -/
def trimStart (cs : List Char) : List Char := cs.dropWhile Char.isWhitespace
def trimEnd (cs : List Char) : List Char := (trimStart cs.reverse).reverse

/-- The number so far is `n`; `digit`: the last character was one. -/
def toNatGo (n : Nat) (digit : Bool) : List Char → Option Nat
  | [] => if digit then some n else none
  | c :: cs =>
    if c = '_' then (if digit then toNatGo n false cs else none)
    else if c.isDigit then toNatGo (n * 10 + (c.toNat - 48)) true cs
    else none

/-- `String.toNat?`: digits, with a `_` only between two of them. -/
def toNat? (s : String) : Option Nat := toNatGo 0 false s.toList

/-- `String.toInt?`. -/
def toInt? (s : String) : Option Int :=
  match s.toList with
  | [] => none
  | c :: cs =>
    if c = '-' then
      match toNatGo 0 false cs with
      | none => none
      | some n => some (0 - Int.ofNat n)
    else
      match toNatGo 0 false (c :: cs) with
      | none => none
      | some n => some (Int.ofNat n)

/-- The parts between the characters for which `p`, as `splitGo`. -/
def splitWhere (p : Char → Bool) (parts : List String) (part : List Char) : List Char → List String
  | [] => (String.ofList part.reverse :: parts).reverse
  | c :: cs => if p c then splitWhere p (String.ofList part.reverse :: parts) [] cs else splitWhere p parts (c :: part) cs

/-! ## They are Lean's functions -/

theorem splitWhere_eq (p : Char → Bool) : ∀ (cs : List Char) (parts part),
    splitWhere p parts part cs = splitFrom p false cs part parts
  | [], parts, part => by simp [splitWhere, splitFrom]
  | c :: cs, parts, part => by
    unfold splitWhere splitFrom
    by_cases h : p c <;> simp [h, splitWhere_eq p cs]
theorem split_ (s : String) (p : Char → Bool) :
    (s.split p).toList.map (fun x => x.copy) = splitWhere p [] [] s.toList := by
  rw [splitWhere_eq]; exact stringSplitP_eq s p
theorem splitChar (s : String) (c : Char) :
    (s.split c).toList.map (fun x => x.copy) = splitWhere (fun x => decide (x = c)) [] [] s.toList := by
  rw [splitWhere_eq]; exact stringSplitC_eq s c
theorem splitT (s : String) (p : Char → Bool) :
    (s.split p).toList.map (fun x => x.toString) = splitWhere p [] [] s.toList := split_ s p
theorem splitCharT (s : String) (c : Char) :
    (s.split c).toList.map (fun x => x.toString) = splitWhere (fun x => decide (x = c)) [] [] s.toList := splitChar s c

theorem isPrefix_eq : ∀ a b, isPrefix a b = a.isPrefixOf b
  | [], _ => by simp [isPrefix]
  | _ :: _, [] => by simp [isPrefix]
  | a :: as, b :: bs => by
    simp only [isPrefix, List.isPrefixOf, isPrefix_eq as bs]
    by_cases h : a = b <;> simp [h]
theorem isInfix_iff (p) : ∀ l, isInfix p l = true ↔ p <:+: l
  | [] => by cases p <;> simp [isInfix]
  | c :: cs => by
    unfold isInfix
    rw [isPrefix_eq, List.infix_cons_iff, ← isInfix_iff p cs, ← List.isPrefixOf_iff_prefix]
    split <;> simp_all

theorem skip_eq (sep parts part) : ∀ (w : List Char) (k : Nat), splitGo sep parts part k w = splitGo sep parts part 0 (w.drop k)
  | [], k => by simp [splitGo]
  | c :: cs, 0 => rfl
  | c :: cs, k + 1 => by
    rw [List.drop_succ_cons, ← skip_eq sep parts part cs k]
    conv => lhs; unfold splitGo
    simp
theorem splitGo_eq (sep : List Char) (hne : sep ≠ []) : ∀ (n : Nat) (w : List Char) (parts part), w.length ≤ n →
    splitGo sep parts part 0 w = parts.reverse ++ (spl sep part w).map String.ofList := by
  intro n
  induction n with
  | zero =>
    intro w parts part h
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    unfold spl splitGo; cases sep <;> simp_all
  | succ n ih =>
    intro w parts part h
    cases w with
    | nil => unfold spl splitGo; cases sep <;> simp_all
    | cons c cs =>
      unfold spl splitGo
      rw [isPrefix_eq]
      by_cases hp : sep.isPrefixOf (c :: cs) = true
      · have hd : (c :: cs).drop sep.length = cs.drop (sep.length - 1) := by
          cases sep with
          | nil => exact absurd rfl hne
          | cons => simp
        rw [ite_eq_left rfl, ite_eq_left hp, dite_eq_left ⟨hne, hp⟩, skip_eq, hd, ih _ _ _ (by simp at h ⊢; omega)]
        simp
      · rw [ite_eq_left rfl, ite_eq_right hp, dite_eq_right (fun x => hp x.2), ih _ _ _ (by simp at h; omega)]
theorem splitOn_eq (s sep : String) : s.splitOn sep = splitOn s sep := by
  unfold splitOn
  split
  · next h => subst h; unfold String.splitOn; simp
  · next h =>
    have hne : sep.toList ≠ [] := fun x => h (by rw [← String.ofList_toList (s := sep), x])
    rw [splitGo_eq _ hne s.toList.length _ _ _ (Nat.le_refl _)]
    have := splitOn_spl s.toList sep.toList hne
    simpa using this

/-- What `sep.intercalate xs` says. -/
def joined (sep : String) (xs : List String) : List Char := sep.toList.intercalate (xs.map String.toList)
theorem joined_cons (sep x y : String) (xs : List String) :
    joined sep (x :: y :: xs) = x.toList ++ (sep.toList ++ joined sep (y :: xs)) := by
  simp [joined, List.intercalate]
theorem joined_pair (sep x y : String) (xs : List String) :
    joined sep (x :: y :: xs) = joined sep ((x ++ sep ++ y) :: xs) := by
  cases xs with
  | nil => simp [joined, List.intercalate]
  | cons z xs => rw [joined_cons, joined_cons, joined_cons]; simp
theorem joined_append (sep : String) {xs ys : List String} (h : joined sep xs = joined sep ys) (hn : xs = [] ↔ ys = []) :
    ∀ l, joined sep (l ++ xs) = joined sep (l ++ ys)
  | [] => h
  | [a] => by
    cases xs with
    | nil => rw [hn.mp rfl]
    | cons x xs => cases ys with
      | nil => exact absurd (hn.mpr rfl) (by simp)
      | cons y ys => simp only [List.cons_append, List.nil_append]; rw [joined_cons, joined_cons, h]
  | a :: b :: l => by
    have := joined_append sep h hn (b :: l)
    simp only [List.cons_append] at this ⊢
    rw [joined_cons, joined_cons, this]
theorem joinPairs_eq (sep : String) : ∀ (n : Nat) (xs out : List String), xs.length ≤ n →
    joined sep (joinPairs sep out xs) = joined sep (out.reverse ++ xs)
  | _, [], out, _ => by simp [joinPairs]
  | _, [x], out, _ => by simp [joinPairs]
  | 0, x :: y :: xs, out, h => by simp at h
  | n + 1, x :: y :: xs, out, h => by
    rw [joinPairs, joinPairs_eq sep n xs _ (by simp at h; omega)]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact (joined_append sep (joined_pair sep x y xs) (by simp) _).symm
theorem joinEach_eq (sep : String) : ∀ (xs : List String) (acc : String), (joinEach sep acc xs).toList = joined sep (acc :: xs)
  | [], acc => by simp [joinEach, joined, List.intercalate]
  | x :: xs, acc => by rw [joinEach, joinEach_eq sep xs, joined_pair]
theorem joinGo_eq (sep : String) (rounds : List String) : ∀ xs, (joinGo sep rounds xs).toList = joined sep xs := by
  induction rounds with
  | nil =>
    intro xs; unfold joinGo
    split
    · simp [joined, List.intercalate]
    · simp [joined, List.intercalate]
    · simp [joined, List.intercalate, List.intersperse]
    · simp [joined, List.intercalate, List.intersperse]
    · simp only []; rw [joinEach_eq]
  | cons r rounds ih =>
    intro xs; unfold joinGo
    split
    · simp [joined, List.intercalate]
    · simp [joined, List.intercalate]
    · simp [joined, List.intercalate, List.intersperse]
    · simp [joined, List.intercalate, List.intersperse]
    · simp only []; rw [ih, joinPairs_eq sep _ _ _ (Nat.le_refl _)]; rfl
theorem intercalate_eq (sep : String) (xs : List String) : sep.intercalate xs = intercalate sep xs := by
  apply String.toList_injective
  rw [String.toList_intercalate, intercalate, joinGo_eq]; rfl

theorem toNatGo_eq : ∀ (cs : List Char) (n : Nat) (b : Bool), toNatGo n b cs =
    if stringIsNat.go cs b then some (cs.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)) n) else none
  | [], n, b => by cases b <;> simp [toNatGo, stringIsNat.go]
  | c :: cs, n, b => by
    have h48 : '0'.toNat = 48 := rfl
    unfold toNatGo stringIsNat.go
    by_cases h : c = '_'
    · cases b <;> simp [h, toNatGo_eq cs]
    · by_cases hd : c.isDigit <;> simp [h, hd, toNatGo_eq cs, h48]
theorem toNat_eq (s : String) : s.toNat? = toNat? s := by
  rw [stringToNat?_eq, stringToNat?, toNat?, toNatGo_eq]; rfl
theorem toNatS (s : Slice) : s.toNat? = toNat? s.copy := by
  rw [stringToNat?_slice, stringToNat?, toNat?, toNatGo_eq]; rfl
theorem toInt_impl (s : String) : stringToInt? s = toInt? s := by
  have key (cs : List Char) : stringToNat? (String.ofList cs) = toNatGo 0 false cs := by
    rw [toNatGo_eq, stringToNat?, stringIsNat]; simp
  have h (s : String) : stringToNat? s = toNatGo 0 false s.toList := by rw [← key, String.ofList_toList]
  unfold stringToInt? toInt?
  cases hs : s.toList with
  | nil => simp [h, hs, toNatGo]
  | cons c cs =>
    by_cases hc : c = '-'
    · subst hc; simp only [ite_true, key]
      cases toNatGo 0 false cs <;> simp
    · simp only [hc, ite_false]
      split
      · simp_all
      · rw [h, hs]; cases toNatGo 0 false (c :: cs) <;> rfl
theorem toInt_eq (s : String) : s.toInt? = toInt? s := by rw [stringToInt?_eq, toInt_impl]
theorem toIntS (s : Slice) : s.toInt? = toInt? s.copy := by rw [stringToInt?_slice, toInt_impl]

theorem startsS (s : Slice) (p : String) : s.startsWith p = isPrefix p.toList s.copy.toList := by
  rw [isPrefix_eq]; exact stringStartsWith_slice s p
theorem starts (s p : String) : s.startsWith p = isPrefix p.toList s.toList := by
  rw [isPrefix_eq]; exact stringStartsWith_eq s p
theorem isPrefixOf_ (p s : String) : p.isPrefixOf s = isPrefix p.toList s.toList := by
  rw [isPrefix_eq]; exact stringStartsWith_isPrefixOf p s
theorem endsS (s : Slice) (p : String) : s.endsWith p = isPrefix p.toList.reverse s.copy.toList.reverse := by
  rw [isPrefix_eq]; exact stringEndsWith_slice s p
theorem ends_ (s p : String) : s.endsWith p = isPrefix p.toList.reverse s.toList.reverse := by
  rw [isPrefix_eq]; exact stringEndsWith_eq s p
theorem startsCharS (s : Slice) (c : Char) : s.startsWith c = isPrefix [c] s.copy.toList := by
  rw [Slice.startsWith_char_eq_head?, isPrefix_eq]
  cases s.copy.toList <;> simp [List.isPrefixOf, BEq.comm (α := Char)]
theorem startsChar (s : String) (c : Char) : s.startsWith c = isPrefix [c] s.toList := by
  rw [String.startsWith_char_eq_head?, isPrefix_eq]
  cases s.toList <;> simp [List.isPrefixOf, BEq.comm (α := Char)]
theorem endsCharS (s : Slice) (c : Char) : s.endsWith c = isPrefix [c] s.copy.toList.reverse := by
  rw [Slice.endsWith_char_eq_getLast?, isPrefix_eq, ← List.head?_reverse]
  cases s.copy.toList.reverse <;> simp [List.isPrefixOf, BEq.comm (α := Char)]
theorem endsChar (s : String) (c : Char) : s.endsWith c = isPrefix [c] s.toList.reverse := by
  rw [String.endsWith_char_eq_getLast?, isPrefix_eq, ← List.head?_reverse]
  cases s.toList.reverse <;> simp [List.isPrefixOf, BEq.comm (α := Char)]
theorem containsS (s : Slice) (p : String) : s.contains p = isInfix p.toList s.copy.toList := by
  rw [Bool.eq_iff_iff, Slice.contains_string_iff, isInfix_iff]
theorem contains_ (s p : String) : s.contains p = isInfix p.toList s.toList := by
  rw [Bool.eq_iff_iff, String.contains_string_iff, isInfix_iff]
theorem containsCharS (s : Slice) (c : Char) : s.contains c = s.copy.toList.any (fun x => decide (x = c)) := by
  rw [Slice.contains_char_eq, Bool.eq_iff_iff]; simp
theorem containsChar (s : String) (c : Char) : s.contains c = s.toList.any (fun x => decide (x = c)) := by
  rw [String.contains_char_eq, Bool.eq_iff_iff]; simp
theorem containsPS (s : Slice) (p : Char → Bool) : s.contains p = s.copy.toList.any p := Slice.contains_bool_eq
theorem containsP (s : String) (p : Char → Bool) : s.contains p = s.toList.any p := String.contains_bool_eq
theorem anyP (s : String) (p : Char → Bool) : s.any p = s.toList.any p := String.contains_bool_eq
theorem anyPS (s : Slice) (p : Char → Bool) : s.any p = s.copy.toList.any p := Slice.contains_bool_eq
theorem allPS (s : Slice) (p : Char → Bool) : s.all p = s.copy.toList.all p := Slice.all_bool_eq
theorem allP (s : String) (p : Char → Bool) : s.all p = s.toList.all p := String.all_bool_eq
theorem isEmptyS (s : Slice) : s.isEmpty = decide (s.copy = "") := by
  rw [Bool.eq_iff_iff]; simp

theorem copy_toSlice_ (s : String) : s.toSlice.copy = s := String.copy_toSlice
theorem takeS (s : Slice) (n : Nat) : (s.take n).copy = String.ofList (s.copy.toList.take n) := stringTake_slice s n
theorem take_ (s : String) (n : Nat) : (s.take n).copy = String.ofList (s.toList.take n) := stringTake_eq s n
theorem dropS (s : Slice) (n : Nat) : (s.drop n).copy = String.ofList (s.copy.toList.drop n) := stringDrop_slice s n
theorem drop_ (s : String) (n : Nat) : (s.drop n).copy = String.ofList (s.toList.drop n) := stringDrop_eq s n
/-- Without its last `n` characters. -/
def dropEnd (s : String) (n : Nat) : String := String.ofList (s.toList.reverse.drop n).reverse
/-- Its last `n` characters. -/
def takeEnd (s : String) (n : Nat) : String := String.ofList (s.toList.reverse.take n).reverse
theorem dropEnd_impl (s : String) (n : Nat) : stringDropEnd s n = dropEnd s n := by
  unfold stringDropEnd dropEnd; rw [List.drop_reverse, List.reverse_reverse]
theorem takeEnd_impl (s : String) (n : Nat) : stringTakeEnd s n = takeEnd s n := by
  unfold stringTakeEnd takeEnd; rw [List.take_reverse, List.reverse_reverse]
theorem dropEndS (s : Slice) (n : Nat) : (s.dropEnd n).copy = dropEnd s.copy n := by rw [stringDropEnd_slice, dropEnd_impl]
theorem dropEnd_ (s : String) (n : Nat) : (s.dropEnd n).copy = dropEnd s n := by rw [stringDropEnd_eq, dropEnd_impl]
theorem takeEndS (s : Slice) (n : Nat) : (s.takeEnd n).copy = takeEnd s.copy n := by rw [stringTakeEnd_slice, takeEnd_impl]
theorem takeEnd_ (s : String) (n : Nat) : (s.takeEnd n).copy = takeEnd s n := by rw [stringTakeEnd_eq, takeEnd_impl]
theorem takeWhileS (s : Slice) (p : Char → Bool) : (s.takeWhile p).copy = String.ofList (s.copy.toList.takeWhile p) :=
  stringTakeWhileP_slice s p
theorem takeWhile_ (s : String) (p : Char → Bool) : (s.takeWhile p).copy = String.ofList (s.toList.takeWhile p) :=
  stringTakeWhileP_eq s p
theorem dropWhileS (s : Slice) (p : Char → Bool) : (s.dropWhile p).copy = String.ofList (s.copy.toList.dropWhile p) :=
  stringDropWhileP_slice s p
theorem dropWhile_ (s : String) (p : Char → Bool) : (s.dropWhile p).copy = String.ofList (s.toList.dropWhile p) :=
  stringDropWhileP_eq s p
theorem trimStartS (s : Slice) : s.trimAsciiStart.copy = String.ofList (trimStart s.copy.toList) := stringTrimAsciiStart_slice s
theorem trimStart_ (s : String) : s.trimAsciiStart.copy = String.ofList (trimStart s.toList) := stringTrimAsciiStart_eq s
theorem trimEnd_impl (s : String) : stringTrimAsciiEnd s = String.ofList (trimEnd s.toList) := rfl
theorem trimEndS (s : Slice) : s.trimAsciiEnd.copy = String.ofList (trimEnd s.copy.toList) := stringTrimAsciiEnd_slice s
theorem trimEnd_ (s : String) : s.trimAsciiEnd.copy = String.ofList (trimEnd s.toList) := stringTrimAsciiEnd_eq s
theorem trimS (s : Slice) : s.trimAscii.copy = String.ofList (trimEnd (trimStart s.copy.toList)) := by
  rw [stringTrimAscii_slice, stringTrimAscii, trimEnd_impl, stringTrimAsciiStart, stringDropWhileP, String.toList_ofList]; rfl
theorem trim_ (s : String) : s.trimAscii.copy = String.ofList (trimEnd (trimStart s.toList)) := by
  have := trimS s.toSlice; rwa [copy_toSlice] at this
theorem toString_ (s : Slice) : s.toString = s.copy := rfl

theorem map_ (f : Char → Char) (s : String) : s.map f = String.ofList (s.toList.map f) :=
  String.toList_injective (by rw [String.toList_map, String.toList_ofList])
set_option linter.deprecated false in
theorem mk_ (cs : List Char) : String.mk cs = String.ofList cs := rfl
theorem push_ (s : String) (c : Char) : s.push c = s ++ String.ofList [c] := String.toList_injective (by simp)
theorem singleton_ (c : Char) : String.singleton c = String.ofList [c] := String.singleton_eq_ofList
theorem foldl_ {β : Type} (f : β → Char → β) (b : β) (s : String) : s.foldl f b = s.toList.foldl f b := String.foldl_eq_foldl_toList
theorem foldlS {β : Type} (f : β → Char → β) (b : β) (s : Slice) : s.foldl f b = s.copy.toList.foldl f b := Slice.foldl_eq_foldl_toList
theorem intRepr (a : Int) : a.repr = if a < 0 then "-" ++ Nat.repr (0 - a).toNat else Nat.repr a.toNat := by
  cases a with
  | ofNat n => rw [ite_eq_right (by simp)]; rfl
  | negSucc n => rw [ite_eq_left (by omega)]; show "-" ++ _ = _; congr 2; omega

theorem front_ (s : String) : s.front = s.toList.head?.getD 'A' := by rw [String.front, String.Slice.front, String.Slice.front?_eq]; simp
theorem frontS (s : Slice) : s.front = s.copy.toList.head?.getD 'A' := by rw [String.Slice.front, String.Slice.front?_eq]; rfl
theorem back_ (s : String) : s.back = s.toList.getLast?.getD 'A' := by rw [String.back, String.Slice.back, String.Slice.back?_eq]; simp
theorem backS (s : Slice) : s.back = s.copy.toList.getLast?.getD 'A' := by rw [String.Slice.back, String.Slice.back?_eq]; rfl
theorem frontO (s : String) : s.front? = s.toList.head? := String.front?_eq
theorem frontOS (s : Slice) : s.front? = s.copy.toList.head? := String.Slice.front?_eq
theorem backO (s : String) : s.back? = s.toList.getLast? := String.back?_eq
theorem backOS (s : Slice) : s.back? = s.copy.toList.getLast? := String.Slice.back?_eq

set_option linter.deprecated false in
/-- These equations, by the function they are for, as `asOp`. -/
def table : List (Lean.Name × Option Lean.Name × Lean.Name) :=
  ([(``String.front, [``front_]), (``Slice.front, [``frontS]), (``String.back, [``back_]), (``Slice.back, [``backS]),
    (``String.front?, [``frontO]), (``Slice.front?, [``frontOS]), (``String.back?, [``backO]), (``Slice.back?, [``backOS]),
    (``String.splitOn, [``splitOn_eq]), (``String.intercalate, [``intercalate_eq]),
    (``String.toNat?, [``toNat_eq]), (``Slice.toNat?, [``toNatS]), (``String.toInt?, [``toInt_eq]), (``Slice.toInt?, [``toIntS]),
    (``String.startsWith, [``starts, ``startsChar]), (``Slice.startsWith, [``startsS, ``startsCharS]), (``String.isPrefixOf, [``isPrefixOf_]),
    (``String.endsWith, [``ends_, ``endsChar]), (``Slice.endsWith, [``endsS, ``endsCharS]),
    (``String.contains, [``contains_, ``containsChar, ``containsP]), (``Slice.contains, [``containsS, ``containsCharS, ``containsPS]),
    (``String.any, [``anyP]), (``Slice.any, [``anyPS]), (``String.all, [``allP]), (``Slice.all, [``allPS]), (``Slice.isEmpty, [``isEmptyS]),
    (``Slice.copy, [``copy_toSlice_, ``take_, ``takeS, ``drop_, ``dropS, ``dropEnd_, ``dropEndS, ``takeEnd_, ``takeEndS,
      ``takeWhile_, ``takeWhileS, ``dropWhile_, ``dropWhileS, ``trim_, ``trimS, ``trimStart_, ``trimStartS, ``trimEnd_, ``trimEndS]),
    (``List.map, [``split_, ``splitChar, ``splitT, ``splitCharT]),
    (``Slice.toString, [``toString_]), (``String.map, [``map_]), (``String.push, [``push_]), (``String.mk, [``mk_]), (``String.singleton, [``singleton_]),
    (``String.foldl, [``foldl_]), (``Slice.foldl, [``foldlS]), (``Int.repr, [``intRepr])] : List (Lean.Name × List Lean.Name)).flatMap
    fun (f, ts) => ts.map fun t => (f, none, t)
end Leanto.Core.Str
