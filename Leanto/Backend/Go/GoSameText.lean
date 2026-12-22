import Leanto.Backend.Go.GoSame
/-!
# Go that is the same does the same

Cases of a `switch` that do the same are written once.
-/
namespace Leanto.Backend.Go.Tree
open Check.Read Model

mutual
theorem sameX_eq : ∀ {a b : X}, sameX a b = true → a = b
  | .id _, b, h | .str _, b, h | .sym _, b, h | .int .., b, h | .chr _, b, h => by cases b <;> simp_all [sameX]
  | .un _ a, b, h | .kw _ a, b, h | .cast _ a, b, h | .mem a _, b, h | .dots a, b, h | .isNull a, b, h | .isA a _ _, b, h => by
    cases b <;> simp only [sameX, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    simp [sameX_eq (a := a) (by first | exact h | exact h.2), h]
  | .bin _ a a', b, h => by
    cases b <;> simp only [sameX, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [h.1.1, sameX_eq h.1.2, sameX_eq h.2]
  | .idx a a', b, h => by
    cases b <;> simp only [sameX, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [sameX_eq h.1, sameX_eq h.2]
  | .cond a a' a'', b, h | .slice a a' a'', b, h => by
    cases b <;> simp only [sameX, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [sameX_eq h.1.1, sameX_eq h.1.2, sameX_eq h.2]
  | .call f as, b, h => by
    cases b <;> simp only [sameX, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [sameX_eq h.1, sameL_eq h.2]
  | .tup as, b, h | .arr as, b, h => by
    cases b <;> simp only [sameX, Bool.false_eq_true] at h
    rw [sameL_eq h]
  | .new _ as, b, h => by
    cases b <;> simp only [sameX, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [h.1, sameL_eq h.2]
  | .obj _ fs, b, h => by
    cases b <;> simp only [sameX, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [h.1, sameF_eq h.2]
theorem sameL_eq : ∀ {as bs : List X}, sameL as bs = true → as = bs
  | [], bs, h => by cases bs <;> simp_all [sameL]
  | a :: as, bs, h => by
    cases bs <;> simp only [sameL, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [sameX_eq h.1, sameL_eq h.2]
theorem sameF_eq : ∀ {as bs : List (String × X)}, sameF as bs = true → as = bs
  | [], bs, h => by cases bs <;> simp_all [sameF]
  | (f, a) :: as, bs, h => by
    cases bs <;> simp only [sameF, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [sameX_eq h.1.2, sameF_eq h.2, h.1.1]
end
theorem sameO_eq {a b : Option X} (h : sameO a b = true) : a = b := by
  cases a <;> cases b <;> simp only [sameO, Bool.false_eq_true] at h
  · rfl
  · rw [sameX_eq h]

variable {M : Module}
/-- What is asked of two cases' bodies. -/
def Same2 (n : Nat) (M : Module) (a b : List S) : Prop := ∀ σ, stmts n M σ a = stmts n M σ b
theorem case_same {n} (h : ∀ a b, sameSs a b = true → Same2 n M a b) {v : Val} : ∀ {cs cs' : List (List X × Option String × List S)} {d d'}, sameCs cs cs' = true →
    (d = none ∧ d' = none ∨ ∃ a b, d = some a ∧ d' = some b ∧ sameSs a b = true) →
    (caseOf v cs d = none ∧ caseOf v cs' d' = none) ∨ ∃ a b, caseOf v cs d = some a ∧ caseOf v cs' d' = some b ∧ Same2 n M a b
  | [], cs', d, d', hc, hd => by
    cases cs' <;> simp only [sameCs, Bool.false_eq_true] at hc
    rcases hd with ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, e⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨a, b, rfl, rfl, h a b e⟩
  | (ls, z, a) :: cs, cs', d, d', hc, hd => by
    cases cs' with
    | nil => simp only [sameCs, Bool.false_eq_true] at hc
    | cons c cs' =>
      obtain ⟨ks, z', b⟩ := c
      simp only [sameCs, Bool.and_eq_true] at hc
      have := sameL_eq hc.1.1; subst this
      unfold caseOf
      cases isOf v (ls.filterMap labelOf) with
      | none => exact .inl ⟨rfl, rfl⟩
      | some is =>
        cases is
        · simpa using case_same h hc.2 hd
        · exact .inr ⟨a, b, rfl, rfl, h a b hc.1.2⟩
theorem same_runs : ∀ n, (∀ a b, sameSs a b = true → Same2 n M a b) ∧ (∀ a b, sameS a b = true → ∀ σ, stmt n M σ a = stmt n M σ b) ∧
    ∀ a b, sameSs a b = true → ∀ σ, loop n M σ a = loop n M σ b
  | 0 => ⟨fun _ _ _ _ => by simp only [stmts], fun _ _ _ _ => by simp only [stmt], fun _ _ _ _ => by simp only [loop]⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := same_runs n
    refine ⟨?_, ?_, ?_⟩
    · intro a b h σ
      cases a <;> cases b <;> simp only [sameSs, Bool.and_eq_true, Bool.false_eq_true] at h
      · rfl
      · simp only [stmts, h2 _ _ h.1, funext fun σ => h1 _ _ h.2 σ]
    · intro a b h σ
      cases a with
      | decl x t e =>
        cases b <;> simp only [sameS, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
        rw [h.1, sameO_eq h.2]; rename_i e'; cases e' <;> simp only [stmt]
      | set x e => cases b <;> simp only [sameS, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h; rw [h.1, sameX_eq h.2]
      | setF x f e => cases b <;> simp only [sameS, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h; rw [h.1.1, h.1.2, sameX_eq h.2]
      | ret e => cases b <;> simp only [sameS, Bool.false_eq_true] at h; rw [sameX_eq h]
      | run e => cases b <;> simp only [sameS, Bool.false_eq_true] at h; rw [sameX_eq h]
      | cont => cases b <;> simp only [sameS, Bool.false_eq_true] at h; rfl
      | block a => cases b <;> simp only [sameS, Bool.false_eq_true] at h; simp only [stmt, h1 _ _ h σ]
      | loop a => cases b <;> simp only [sameS, Bool.false_eq_true] at h; simp only [stmt, h3 _ _ h σ]
      | ifS p a a' =>
        cases b <;> simp only [sameS, Bool.and_eq_true, Bool.false_eq_true] at h
        rename_i q b b'
        have := sameX_eq h.1.1; subst this
        rw [stmt.eq_def, stmt.eq_def]; dsimp only
        have e1 : ∀ σ, stmts n M σ a = stmts n M σ b := h1 _ _ h.1.2; have e2 : ∀ σ, stmts n M σ a' = stmts n M σ b' := h1 _ _ h.2; cases p with | isA e ts z => cases z <;> simp only [e1, e2] | _ => simp only [e1, e2]
      | switch e cs d =>
        cases b with
        | switch f cs' d' =>
          have hd : sameX e f = true ∧ sameCs cs cs' = true ∧ (d = none ∧ d' = none ∨ ∃ a b, d = some a ∧ d' = some b ∧ sameSs a b = true) := by
            cases d <;> cases d' <;> simp only [sameS, Bool.and_eq_true, Bool.false_eq_true] at h
            · exact ⟨h.1, h.2, .inl ⟨rfl, rfl⟩⟩
            · exact ⟨h.1.1, h.1.2, .inr ⟨_, _, rfl, rfl, h.2⟩⟩
          have := sameX_eq hd.1; subst this
          simp only [stmt]
          congr 1; funext v
          rcases case_same (n := n) (M := M) h1 (v := v) hd.2.1 hd.2.2 with ⟨a, b⟩ | ⟨a, b, a1, b1, e⟩
          · rw [a, b]
          · rw [a1, b1]; simp only [Option.bind_some, e σ]
        | _ => cases d <;> simp only [sameS, Bool.false_eq_true] at h
    · intro a b h σ
      simp only [loop, h1 _ _ h σ, funext fun σ => h3 _ _ h σ]

end Leanto.Backend.Go.Tree
