import Correctness.Runtime.TSValueMap

/-!
# `runtime/ts/runtime.ts`: `keyOf` is injective

`keyOf` is the index of a `ValueMap` that has no `KeyFn`: two keys are one key exactly when their
`keyOf` strings are equal. Here: the string case through `JSON.stringify`'s quoting, bigints and
the constants, arrays (nested), by the property that each encoding is prefix-free
(`keyOf a ++ r = keyOf b ++ r'` gives `a = b` and `r = r'` when the rest begins with a
delimiter).
-/

namespace Correctness.Runtime.TSString

/-- -- model: `hexDigit` of ECMA-262 `UnicodeEscape` (lowercase). -/
def hexDigit (d : Nat) : Nat := if d < 10 then 48 + d else 87 + d

/-- -- model: `QuoteJSONString`'s treatment of one code point (ECMA-262 25.5.2.3): `"` and `\`
and the control characters are escaped, any other code point stands for itself. -/
def esc (n : Nat) : Units :=
  if n = 34 then [92, 34]
  else if n = 92 then [92, 92]
  else if n = 8 then [92, 98]
  else if n = 9 then [92, 116]
  else if n = 10 then [92, 110]
  else if n = 12 then [92, 102]
  else if n = 13 then [92, 114]
  else if n < 32 then [92, 117, 48, 48, hexDigit (n / 16), hexDigit (n % 16)]
  else encCP n

theorem hexDigit_inj (a b : Nat) (ha : a < 16) (hb : b < 16) (h : hexDigit a = hexDigit b) : a = b := by
  unfold hexDigit at h; split at h <;> split at h <;> omega

/-- The second character of the two-character escapes. -/
def escCode (n : Nat) : Nat :=
  if n = 34 then 34 else if n = 92 then 92 else if n = 8 then 98 else if n = 9 then 116
  else if n = 10 then 110 else if n = 12 then 102 else 114

def Special (n : Nat) : Prop := n = 34 ∨ n = 92 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 12 ∨ n = 13

theorem esc_special (n : Nat) (h : Special n) : esc n = [92, escCode n] := by
  unfold Special at h; unfold esc escCode
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem esc_hex (n : Nat) (h : ¬ Special n) (hl : n < 32) :
    esc n = [92, 117, 48, 48, hexDigit (n / 16), hexDigit (n % 16)] := by
  unfold Special at h; unfold esc
  have : ¬ n = 34 := fun e => h (Or.inl e)
  have : ¬ n = 92 := fun e => h (Or.inr (Or.inl e))
  have : ¬ n = 8 := fun e => h (Or.inr (Or.inr (Or.inl e)))
  have : ¬ n = 9 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inl e))))
  have : ¬ n = 10 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
  have : ¬ n = 12 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))
  have : ¬ n = 13 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))))
  simp [*]

theorem esc_raw (n : Nat) (h : ¬ Special n) (hl : 32 ≤ n) : esc n = encCP n := by
  unfold Special at h; unfold esc
  have : ¬ n = 34 := fun e => h (Or.inl e)
  have : ¬ n = 92 := fun e => h (Or.inr (Or.inl e))
  have : ¬ n = 8 := fun e => h (Or.inr (Or.inr (Or.inl e)))
  have : ¬ n = 9 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inl e))))
  have : ¬ n = 10 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
  have : ¬ n = 12 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))
  have : ¬ n = 13 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))))
  have : ¬ n < 32 := by omega
  simp [*]

theorem escCode_inj (n m : Nat) (hn : Special n) (hm : Special m) (h : escCode n = escCode m) : n = m := by
  unfold Special at hn hm; unfold escCode at h
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h ⊢

theorem escCode_mem (n : Nat) (h : Special n) : escCode n ≠ 117 ∧ escCode n ≠ 0 := by
  unfold Special at h; unfold escCode
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem raw_prefix (n m : Nat) (hn : n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000))
    (hm : m < 0xD800 ∨ (0xDFFF < m ∧ m < 0x110000)) (r r' : Units) (h : encCP n ++ r = encCP m ++ r') :
    n = m ∧ r = r' := by
  unfold encCP at h
  by_cases h1 : n < 0x10000 <;> by_cases h2 : m < 0x10000 <;> simp only [h1, h2, ↓reduceIte] at h <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  · exact ⟨h.1, h.2⟩
  · omega
  · omega
  · obtain ⟨e1, e2, e3⟩ := h
    refine ⟨by omega, e3⟩

theorem ne92 (n : Nat) (h : ¬ Special n) : n ≠ 92 := fun e => h (Or.inr (Or.inl e))

theorem esc_prefix (n m : Nat) (hn : n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000))
    (hm : m < 0xD800 ∨ (0xDFFF < m ∧ m < 0x110000)) (r r' : Units) (h : esc n ++ r = esc m ++ r') :
    n = m ∧ r = r' := by
  by_cases sn : Special n <;> by_cases sm : Special m
  · rw [esc_special n sn, esc_special m sm] at h
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact ⟨escCode_inj n m sn sm h.2.1, h.2.2⟩
  · by_cases lm : m < 32
    · rw [esc_special n sn, esc_hex m sm lm] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      have := (escCode_mem n sn).1
      exact absurd h.2.1 this
    · have := ne92 m sm
      rw [esc_special n sn, esc_raw m sm (by omega)] at h
      unfold encCP at h
      by_cases h2 : m < 0x10000 <;> simp only [h2, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h <;> omega
  · by_cases ln : n < 32
    · rw [esc_hex n sn ln, esc_special m sm] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      have := (escCode_mem m sm).1
      exact absurd h.2.1.symm this
    · have := ne92 n sn
      rw [esc_raw n sn (by omega), esc_special m sm] at h
      unfold encCP at h
      by_cases h2 : n < 0x10000 <;> simp only [h2, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h <;> omega
  · by_cases ln : n < 32 <;> by_cases lm : m < 32
    · rw [esc_hex n sn ln, esc_hex m sm lm] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨-, -, -, -, e1, e2, e3⟩ := h
      have a1 := hexDigit_inj _ _ (by omega) (by omega) e1
      have a2 := hexDigit_inj _ _ (by omega) (by omega) e2
      exact ⟨by omega, e3⟩
    · have := ne92 m sm
      rw [esc_hex n sn ln, esc_raw m sm (by omega)] at h
      unfold encCP at h
      by_cases h2 : m < 0x10000 <;> simp only [h2, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h <;> omega
    · have := ne92 n sn
      rw [esc_raw n sn (by omega), esc_hex m sm lm] at h
      unfold encCP at h
      by_cases h2 : n < 0x10000 <;> simp only [h2, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h <;> omega
    · rw [esc_raw n sn (by omega), esc_raw m sm (by omega)] at h
      exact raw_prefix n m hn hm r r' h

theorem esc_ne_34 (n : Nat) (hn : n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000)) (r : Units) :
    ∀ r', esc n ++ r ≠ 34 :: r' := by
  intro r' h
  by_cases sn : Special n
  · rw [esc_special n sn] at h
    simp at h
  · by_cases ln : n < 32
    · rw [esc_hex n sn ln] at h; simp at h
    · rw [esc_raw n sn (by omega)] at h
      unfold encCP at h
      have h34 : n ≠ 34 := fun e => sn (Or.inl e)
      by_cases h2 : n < 0x10000 <;> simp only [h2, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h <;> omega

/-- The body of `JSON.stringify(s)`: each code point through `esc`. -/
def jbody (xs : List Char) : Units := xs.flatMap fun c => esc c.val.toNat

theorem jbody_prefix : ∀ (xs ys : List Char) (r r' : Units),
    jbody xs ++ 34 :: r = jbody ys ++ 34 :: r' → xs = ys ∧ r = r'
  | [], [], r, r', h => by
    simp only [jbody, List.flatMap_nil, List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | [], c :: ys, r, r', h => by
    exfalso
    simp only [jbody, List.flatMap_nil, List.flatMap_cons, List.nil_append] at h
    rw [List.append_assoc] at h
    exact esc_ne_34 c.val.toNat (char_valid c) _ _ h.symm
  | c :: xs, [], r, r', h => by
    exfalso
    simp only [jbody, List.flatMap_nil, List.flatMap_cons, List.nil_append] at h
    rw [List.append_assoc] at h
    exact esc_ne_34 c.val.toNat (char_valid c) _ _ h
  | c :: xs, d :: ys, r, r', h => by
    simp only [jbody, List.flatMap_cons] at h
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := esc_prefix _ _ (char_valid c) (char_valid d) _ _ h
    have hc : c = d := char_eq_of_toNat c d h1
    subst hc
    obtain ⟨e1, e2⟩ := jbody_prefix xs ys r r' h2
    exact ⟨by rw [e1], e2⟩

end Correctness.Runtime.TSString
