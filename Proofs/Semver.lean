import Specs.Semver

/-!
# Proofs: semver precedence

`Version.compare` is rebuilt from the standard library's lexicographic
combinators (`compareLex`, `compareOn`, `List.compareLex`), whose
`Std.TransCmp` instances then give the total preorder. Equality and the
pre-release rule follow by case analysis.
-/

namespace Examples.Semver
open Std

/-! ## Identifiers -/

instance : TransCmp Ident.compare where
  eq_swap {a b} := by
    cases a <;> cases b <;> simp only [Ident.compare, Ordering.swap] <;> exact OrientedCmp.eq_swap
  isLE_trans {a b c} := by
    cases a <;> cases b <;> cases c <;> simp [Ident.compare] <;> exact TransCmp.isLE_trans

theorem Ident.compare_eq_eq {a b : Ident} : a.compare b = .eq ↔ a = b := by
  cases a <;> cases b <;> simp [Ident.compare]

theorem comparePre_eq : comparePre = List.compareLex Ident.compare := by
  funext p q
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons a as ih =>
    cases q with
    | nil => rfl
    | cons b bs =>
      simp only [comparePre, List.compareLex, ih]
      cases a.compare b <;> rfl

/-! ## Pre-releases -/

/-- The pre-release part of `Version.compare`: no pre-release ranks highest. -/
def preCmp (p q : List Ident) : Ordering :=
  match p, q with
  | [], [] => .eq
  | [], _ :: _ => .gt
  | _ :: _, [] => .lt
  | p, q => comparePre p q

instance : TransCmp preCmp where
  eq_swap {p q} := by
    cases p <;> cases q <;> simp only [preCmp, Ordering.swap, comparePre_eq] <;>
      exact OrientedCmp.eq_swap
  isLE_trans {p q r} := by
    cases p <;> cases q <;> cases r <;> simp [preCmp, Ordering.isLE, comparePre_eq] <;>
      exact TransCmp.isLE_trans

instance : LawfulEqCmp Ident.compare where
  eq_of_compare := Ident.compare_eq_eq.mp

theorem preCmp_eq_eq {p q : List Ident} : preCmp p q = .eq ↔ p = q := by
  cases p <;> cases q <;> simp [preCmp, comparePre_eq, LawfulEqCmp.compare_eq_iff_eq]

/-- The pre-release comparison, on versions. -/
def preOf (a b : Version) : Ordering := preCmp a.pre b.pre

instance : TransCmp preOf where
  eq_swap := OrientedCmp.eq_swap (cmp := preCmp)
  isLE_trans := TransCmp.isLE_trans (cmp := preCmp)

/-! ## Versions -/

/-- `Version.compare` is the lexicographic combination of its parts. -/
theorem compare_eq_lex : Version.compare =
    compareLex (compareOn (·.major)) (compareLex (compareOn (·.minor))
      (compareLex (compareOn (·.patch)) preOf)) := by
  funext a b
  rfl

instance : TransCmp Version.compare := by
  rw [compare_eq_lex]; infer_instance

theorem totalPreorder : Spec.totalPreorder := (inferInstance : TransCmp Version.compare)

theorem reflexive : Spec.reflexive := fun _ => ReflCmp.compare_self

theorem antisymmetric : Spec.antisymmetric := fun _ _ => OrientedCmp.eq_swap

theorem transitive : Spec.transitive := fun _ _ _ => TransCmp.isLE_trans

theorem eqIffSamePrecedence : Spec.eqIffSamePrecedence := by
  intro a b
  rw [compare_eq_lex]
  simp [compareLex_eq_eq, compareOn, preOf, preCmp_eq_eq, Spec.SamePrecedence]

theorem prereleaseBelowRelease : Spec.prereleaseBelowRelease := by
  intro a b h1 h2 h3 ha hb
  rw [compare_eq_lex]
  obtain ⟨_, _, _, pre, _⟩ := a
  obtain ⟨_, _, _, pre', _⟩ := b
  simp only at h1 h2 h3 ha hb
  subst h1 h2 h3 hb
  cases pre with
  | nil => contradiction
  | cons _ _ => simp [compareLex, compareOn, preOf, preCmp, ReflCmp.compare_self]

/-! ## Printing and parsing numbers and identifiers -/

/-- The digit fold of `parseNum`. -/
def digitsVal (cs : List Char) : Nat := cs.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

theorem digitChar_val {d : Nat} (h : d < 10) : (Nat.digitChar d).toNat - '0'.toNat = d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem digitChar_ne_zero {d : Nat} (h0 : 0 < d) (h : d < 10) : Nat.digitChar d ≠ '0' := by
  have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem digitsVal_toDigits (n : Nat) : digitsVal (Nat.toDigits 10 n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · simp only [digitsVal, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      exact digitChar_val ‹n < 10›
    · have h := ih (n / 10) (by omega)
      simp only [digitsVal, List.foldl_append, List.foldl_cons, List.foldl_nil] at h ⊢
      rw [h, digitChar_val (Nat.mod_lt _ (by decide))]
      omega

/-- A positive number's digits do not start with `0`. -/
theorem toDigits_head (n : Nat) (h : 0 < n) :
    ∃ c cs, Nat.toDigits 10 n = c :: cs ∧ c ≠ '0' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · exact ⟨_, [], rfl, digitChar_ne_zero h ‹n < 10›⟩
    · obtain ⟨c, cs, hc, hne⟩ := ih (n / 10) (by omega) (by omega)
      exact ⟨c, cs ++ [Nat.digitChar (n % 10)], by rw [hc]; rfl, hne⟩

theorem numRoundTrip : Spec.numRoundTrip := by
  intro n
  have hall : (Nat.toDigits 10 n).all Char.isDigit = true := by
    rw [List.all_eq_true]
    intro c hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hval := digitsVal_toDigits n
  simp only [digitsVal] at hval
  show parseNum (Nat.repr n) = some n
  unfold parseNum
  rw [Nat.toList_repr]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · decide
  · obtain ⟨c, cs, hcs, hne⟩ := toDigits_head n hpos
    rw [hcs] at hall hval ⊢
    dsimp only
    split
    · contradiction
    · rename_i h; injection h with h; exact absurd h hne
    · simp only [hall, ↓reduceIte]; exact congrArg some hval

theorem identRoundTrip : Spec.identRoundTrip := by
  refine ⟨fun n => ?_, fun s hne hid hnum => ?_⟩
  · have h := numRoundTrip n
    have hd : (toString n).toList.all Char.isDigit = true := by
      show (Nat.repr n).toList.all _ = true
      rw [Nat.toList_repr, List.all_eq_true]
      exact fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    have hi : (toString n).toList.all isIdentChar = true := by
      rw [List.all_eq_true] at hd ⊢
      intro c hc
      simp [isIdentChar, Char.isAlphanum, hd c hc]
    have hne : (toString n).toList ≠ [] := by
      show (Nat.repr n).toList ≠ []
      rw [Nat.toList_repr]; exact Nat.toDigits_ne_nil
    have he : (toString n).toList.isEmpty = false := by
      cases h' : (toString n).toList with
      | nil => exact absurd h' hne
      | cons _ _ => rfl
    show parseIdent (toString n) = _
    unfold parseIdent
    simp only [he, hi, hd, Bool.false_or, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, h,
      Option.map_some]
  · have : s.toList ≠ [] := by simpa [String.toList_eq_nil_iff] using hne
    simp [Ident.toString, parseIdent, this, hid, hnum]

end Examples.Semver
