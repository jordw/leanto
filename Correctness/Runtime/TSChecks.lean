import Correctness.Runtime.TSStringFindStr

/-!
# `runtime/ts/runtime.ts`: the argument checks accept exactly Lean's values

`ckStr` (and `ckChar`) accept a string only if it is well-formed UTF-16, which is the model
the string proofs rest on ("a JS string is `enc xs` for a Lean `String`"). `wf_iff` proves that
the loop `wellFormed` runs for short strings accepts exactly the units that are `enc xs` for
some character list `xs`. (The long-string branch is the host's `isWellFormed`; trusted.)
-/

namespace Correctness.Runtime.TSString

/- source: runtime/ts/runtime.ts
function wellFormed(s: string): boolean {
  if (s.length > 64) {
    const w = s as string & { isWellFormed?: () => boolean };
    return w.isWellFormed !== undefined ? w.isWellFormed() : !/[\uD800-\uDFFF]/u.test(s);
  }
  for (let i = 0; i < s.length; i++) {
    const c = s.charCodeAt(i);
    if (c < 0xd800 || c > 0xdfff) continue;
    if (c > 0xdbff) return false;
    const d = s.charCodeAt(i + 1);
    if (!(d >= 0xdc00 && d <= 0xdfff)) return false;
    i++;
  }
  return true;
}
-/
/-- The loop over the units (`charCodeAt` past the end is `NaN`, so the comparisons fail). -/
def wf : Units → Bool
  | [] => true
  | c :: rest =>
    if c < 0xd800 ∨ 0xdfff < c then wf rest
    else if 0xdbff < c then false
    else match rest with
      | d :: rest' => if 0xdc00 ≤ d ∧ d ≤ 0xdfff then wf rest' else false
      | [] => false

theorem wf_enc (xs : List Char) : wf (enc xs) = true := by
  induction xs with
  | nil => simp [enc, wf]
  | cons c cs ih =>
    rw [enc_cons]
    have hv := char_valid c
    have hlt := c.valid
    generalize c.val.toNat = n at hv hlt ⊢
    unfold encCP
    split
    · rename_i h
      have : n < 0xd800 ∨ 0xdfff < n := by omega
      simp only [List.cons_append, List.nil_append]
      unfold wf; simp [this, ih]
    · rename_i h
      simp only [List.cons_append, List.nil_append]
      have h1 : ¬ (0xD800 + (n - 0x10000) / 0x400 < 0xd800 ∨ 0xdfff < 0xD800 + (n - 0x10000) / 0x400) := by
        omega
      have h2 : ¬ (0xdbff < 0xD800 + (n - 0x10000) / 0x400) := by omega
      have h3 : 0xdc00 ≤ 0xDC00 + (n - 0x10000) % 0x400 ∧ 0xDC00 + (n - 0x10000) % 0x400 ≤ 0xdfff := by
        omega
      unfold wf; simp [h1, h2, h3, ih]

theorem enc_of_wf : ∀ (n : Nat) (A : Units), A.length = n → (∀ u ∈ A, u < 0x10000) → wf A = true →
    ∃ xs, A = enc xs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro A hn hb hw
    cases A with
    | nil => exact ⟨[], rfl⟩
    | cons c rest =>
      unfold wf at hw
      by_cases h1 : c < 0xd800 ∨ 0xdfff < c
      · simp only [h1, ↓reduceIte] at hw
        obtain ⟨xs, hxs⟩ := ih rest.length (by simp at hn; omega) rest rfl
          (fun u hu => hb u (List.mem_cons_of_mem _ hu)) hw
        have hcu := hb c List.mem_cons_self
        refine ⟨Char.ofNat c :: xs, ?_⟩
        have hv : c.isValidChar := by unfold Nat.isValidChar; omega
        rw [enc_cons, ofNat_val_valid c hv, ← hxs]
        unfold encCP; simp [hcu]
      · simp only [h1, ↓reduceIte] at hw
        by_cases h2 : 0xdbff < c
        · simp [h2] at hw
        · simp only [h2, ↓reduceIte] at hw
          cases rest with
          | nil => simp at hw
          | cons d rest' =>
            by_cases h3 : 0xdc00 ≤ d ∧ d ≤ 0xdfff
            · simp only [h3, and_self, ↓reduceIte] at hw
              obtain ⟨xs, hxs⟩ := ih rest'.length (by simp at hn; omega) rest' rfl
                (fun u hu => hb u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))) hw
              have cp : (0x10000 + (c - 0xd800) * 0x400 + (d - 0xdc00)).isValidChar := by
                unfold Nat.isValidChar; omega
              refine ⟨Char.ofNat (0x10000 + (c - 0xd800) * 0x400 + (d - 0xdc00)) :: xs, ?_⟩
              rw [enc_cons, ofNat_val_valid _ cp, ← hxs]
              unfold encCP
              have h4 : ¬ (0x10000 + (c - 0xd800) * 0x400 + (d - 0xdc00) < 0x10000) := by omega
              simp only [h4, ↓reduceIte, List.cons_append, List.nil_append]
              have e1 : (0x10000 + (c - 0xd800) * 0x400 + (d - 0xdc00) - 0x10000) / 0x400 = c - 0xd800 := by omega
              have e2 : (0x10000 + (c - 0xd800) * 0x400 + (d - 0xdc00) - 0x10000) % 0x400 = d - 0xdc00 := by omega
              rw [e1, e2]
              have e3 : 0xD800 + (c - 0xd800) = c := by omega
              have e4 : 0xDC00 + (d - 0xdc00) = d := by omega
              rw [e3, e4]
            · simp [h3] at hw

/-- The loop `wellFormed` runs accepts exactly the units of Lean strings. -/
theorem wf_iff (A : Units) (hb : ∀ u ∈ A, u < 0x10000) : wf A = true ↔ ∃ xs, A = enc xs :=
  ⟨enc_of_wf _ A rfl hb, fun ⟨xs, h⟩ => h ▸ wf_enc xs⟩

end Correctness.Runtime.TSString
