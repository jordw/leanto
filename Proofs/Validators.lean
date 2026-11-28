import Specs.Validators

/-!
# Proofs: Luhn and IBAN check digits (`Specs/Validators.lean`)

Luhn: `luhnSum_append` splits the sum of a number around any position, so a
substitution changes only one term, and `w_inj` says that term (a digit,
doubled or not) determines the digit modulo 10. IBAN: the check digits
`98 - (N·100 mod 97)` make `N·100 + d ≡ 98 ≡ 1 (mod 97)`, by `omega` over
`mod97`'s fold.
-/

namespace Examples.Validators.Proof
open Examples.Validators

/-! ## Characters -/

theorem isUpper_iff {c : Char} : c.isUpper = true ↔ 65 ≤ c.toNat ∧ c.toNat ≤ 90 := by
  simp [Char.isUpper, UInt32.le_iff_toNat_le]

theorem isDigit_iff {c : Char} : c.isDigit = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  rw [Char.isDigit_iff_toNat]; rfl

theorem toUpper_eq {c : Char} (h : c.toNat < 97) : c.toUpper = c := by
  unfold Char.toUpper
  split
  · rename_i h'
    have := h'.1
    rw [UInt32.le_iff_toNat_le] at this
    exact absurd this (by change ¬ 97 ≤ c.toNat; omega)
  · rfl

theorem toNat_digitChar {d : Nat} (h : d < 10) : (digitChar d).toNat = 48 + d := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem digitChar_isDigit {d : Nat} (h : d < 10) : (digitChar d).isDigit = true := by
  rw [isDigit_iff, toNat_digitChar h]; omega

theorem digitVal_digitChar {d : Nat} (h : d < 10) : digitVal (digitChar d) = d := by
  simp only [digitVal, toNat_digitChar h]; change 48 + d - 48 = d; omega

theorem digitVal_lt {c : Char} (h : c.isDigit = true) : digitVal c < 10 := by
  have := isDigit_iff.1 h; simp only [digitVal]; change c.toNat - 48 < 10; omega

theorem digitVal_inj {a b : Char} (ha : a.isDigit = true) (hb : b.isDigit = true)
    (h : digitVal a = digitVal b) : a = b := by
  have := isDigit_iff.1 ha; have := isDigit_iff.1 hb
  simp only [digitVal] at h; change a.toNat - 48 = b.toNat - 48 at h
  exact Char.toNat_inj.1 (by omega)

/-! ## Luhn -/

def w (double : Bool) (d : Nat) : Nat := if double then luhnDouble d else d

theorem luhnSum_cons (d : Nat) (ds : List Nat) (f : Bool) :
    luhnSum (d :: ds) f = w f d + luhnSum ds (!f) := by
  simp [luhnSum, w]

theorem luhnSum_append (l₁ l₂ : List Nat) (f : Bool) :
    luhnSum (l₁ ++ l₂) f = luhnSum l₁ f + luhnSum l₂ (if l₁.length % 2 = 0 then f else !f) := by
  induction l₁ generalizing f with
  | nil => simp [luhnSum]
  | cons d l ih =>
    rw [List.cons_append, luhnSum_cons, luhnSum_cons, ih]
    have : (if l.length % 2 = 0 then !f else !!f) = (if (l.length + 1) % 2 = 0 then f else !f) := by
      by_cases h : l.length % 2 = 0
      · simp [h, show ¬ (l.length + 1) % 2 = 0 by omega]
      · simp [h, show (l.length + 1) % 2 = 0 by omega]
    simp only [List.length_cons, this]; omega

/-- Luhn's weighting is a permutation of the digits modulo 10. -/
theorem w_inj (f : Bool) {x y : Nat} (hx : x < 10) (hy : y < 10) (h : w f x % 10 = w f y % 10) : x = y := by
  cases f <;> simp only [w, luhnDouble, Bool.false_eq_true, ite_false, ite_true] at h
  · omega
  · split at h <;> split at h <;> omega

theorem luhnValid_iff (s : String) :
    luhnValid s = true ↔ s.toList ≠ [] ∧ (∀ c ∈ s.toList, c.isDigit = true) ∧
      luhnSum (s.toList.reverse.map digitVal) false % 10 = 0 := by
  simp [luhnValid, and_assoc]

end Examples.Validators.Proof

open Examples.Validators Examples.Validators.Proof

theorem Examples.Validators.luhnCheckDigitValid : Spec.luhnCheckDigitValid := by
  intro s hs
  have hlt : (10 - luhnSum (s.toList.reverse.map digitVal) true % 10) % 10 < 10 := Nat.mod_lt _ (by omega)
  rw [luhnValid_iff, String.toList_push]
  refine ⟨by simp, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hs c hc
    · simp at hc; subst hc; exact digitChar_isDigit hlt
  · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.map_cons, luhnSum_cons, w, Bool.false_eq_true, ite_false, Bool.not_false]
    simp only [luhnCheckDigit, digitVal_digitChar hlt]
    omega

theorem Examples.Validators.luhnDetectsSubstitution : Spec.luhnDetectsSubstitution := by
  intro pre post a b hab hs
  cases ht : luhnValid (String.ofList (pre ++ b :: post)) with
  | false => rfl
  | true =>
    exfalso
    rw [luhnValid_iff, String.toList_ofList] at hs ht
    obtain ⟨_, hsd, hss⟩ := hs
    obtain ⟨_, htd, hts⟩ := ht
    have ha := hsd a (by simp)
    have hb := htd b (by simp)
    simp only [List.reverse_append, List.reverse_cons, List.map_append, List.map_cons,
      List.append_assoc, List.singleton_append, luhnSum_append, luhnSum_cons] at hss hts
    generalize luhnSum (List.map digitVal post.reverse) false = S₁ at hss hts
    generalize (if (List.map digitVal post.reverse).length % 2 = 0 then false else !false) = f at hss hts
    generalize luhnSum (List.map digitVal pre.reverse) (!f) = S₂ at hss hts
    have := w_inj f (digitVal_lt ha) (digitVal_lt hb) (by omega)
    exact hab (digitVal_inj ha hb this)

namespace Examples.Validators.Proof

theorem mod97_snoc (l : List Char) (c : Char) : mod97 (l ++ [c]) =
    if c.isDigit then (mod97 l * 10 + digitVal c) % 97 else (mod97 l * 100 + ibanValue c) % 97 := by
  simp [mod97]

theorem normalize_id {s : String} (h : ∀ c ∈ s.toList, c.isDigit = true ∨ c.isUpper = true) :
    normalize s = s.toList := by
  have hlt : ∀ c ∈ s.toList, 48 ≤ c.toNat ∧ c.toNat < 97 := by
    intro c hc
    rcases h c hc with h | h
    · have := isDigit_iff.1 h; omega
    · have := isUpper_iff.1 h; omega
  have hf : s.toList.filter (· != ' ') = s.toList := by
    rw [List.filter_eq_self]
    intro c hc
    have := hlt c hc
    have : c ≠ ' ' := fun e => by subst e; revert this; decide
    simpa using this
  simp only [normalize, hf]
  have : ∀ l : List Char, (∀ c ∈ l, 48 ≤ c.toNat ∧ c.toNat < 97) → l.map Char.toUpper = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.map_cons, toUpper_eq (hl c (by simp)).2, ih (fun c hc => hl c (by simp [hc]))]
  exact this _ hlt

end Examples.Validators.Proof

theorem Examples.Validators.ibanCheckDigitsValid : Spec.ibanCheckDigitsValid := by
  intro c1 c2 bban h1 h2 hne hlen hb
  have hct : (String.ofList [c1, c2]).toList = [c1, c2] := String.toList_ofList
  generalize String.ofList [c1, c2] = country at hct ⊢
  -- the check digits
  generalize hR : mod97 (bban.toList ++ [c1, c2]) = R
  have hr : mod97 (bban.toList ++ country.toList ++ ['0', '0']) = R * 10 % 97 * 10 % 97 := by
    rw [hct, show bban.toList ++ [c1, c2] ++ ['0', '0'] = bban.toList ++ [c1, c2] ++ ['0'] ++ ['0']
      by simp, mod97_snoc, mod97_snoc, hR]
    simp [show ('0' : Char).isDigit = true by decide, show digitVal '0' = 0 by rfl]
  generalize hd : 98 - mod97 (bban.toList ++ country.toList ++ ['0', '0']) = d
  have hd' : d = 98 - R * 10 % 97 * 10 % 97 := by omega
  have hd10 : d / 10 < 10 := by omega
  have hdm : d % 10 < 10 := Nat.mod_lt _ (by omega)
  have hcd : (ibanCheckDigits country bban).toList = [digitChar (d / 10), digitChar (d % 10)] := by
    simp only [ibanCheckDigits]; rw [hd, String.toList_ofList]
  -- the whole string is already normalized
  have hs : (country ++ ibanCheckDigits country bban ++ bban).toList =
      c1 :: c2 :: digitChar (d / 10) :: digitChar (d % 10) :: bban.toList := by
    rw [String.toList_append, String.toList_append, hct, hcd]; rfl
  have hn : normalize (country ++ ibanCheckDigits country bban ++ bban) =
      c1 :: c2 :: digitChar (d / 10) :: digitChar (d % 10) :: bban.toList := by
    rw [normalize_id, hs]
    rw [hs]
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | hc
    · exact .inr h1
    · exact .inr h2
    · exact .inl (digitChar_isDigit hd10)
    · exact .inl (digitChar_isDigit hdm)
    · exact hb c hc
  -- the check
  have hm : mod97 (bban.toList ++ [c1, c2, digitChar (d / 10), digitChar (d % 10)]) = 1 := by
    rw [show bban.toList ++ [c1, c2, digitChar (d / 10), digitChar (d % 10)] =
      bban.toList ++ [c1, c2] ++ [digitChar (d / 10)] ++ [digitChar (d % 10)] by simp,
      mod97_snoc, mod97_snoc, hR]
    simp only [digitChar_isDigit hd10, digitChar_isDigit hdm, ite_true, digitVal_digitChar hd10,
      digitVal_digitChar hdm]
    omega
  have hbl : bban.toList.length ≤ 30 := by rw [String.length_toList]; exact hlen
  rw [ibanValid, hn]
  simp [h1, h2, digitChar_isDigit hd10, digitChar_isDigit hdm, hne, hbl, hm, List.all_eq_true]
  exact hb
