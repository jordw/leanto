import Correctness.Runtime.TSStringFindStr

namespace Correctness.Runtime.TSString

theorem extract_mid (pre mid rest : List Char) :
    (String.Pos.Raw.extract (String.ofList (pre ++ mid ++ rest)) ⟨(bytesL pre).length⟩
      ⟨(bytesL pre).length + (bytesL mid).length⟩).toList = mid := by
  cases mid with
  | nil =>
    unfold String.Pos.Raw.extract
    simp [bytesL_nil]
  | cons c cs =>
    have hpos := Char.utf8Size_pos c
    have hlen : (bytesL (c :: cs)).length = c.utf8Size + (bytesL cs).length := by
      rw [bytesL_cons', List.length_append, encBytes_length]
    have hlt : (bytesL pre).length < (bytesL pre).length + (bytesL (c :: cs)).length := by omega
    rw [extract_toList _ _ _ hlt]
    have key := go₁_eq (pre ++ c :: cs ++ rest) 0 (bytesL pre).length
      ((bytesL pre).length + (bytesL (c :: cs)).length) hlt
    generalize String.Pos.Raw.extract.go₁ (pre ++ c :: cs ++ rest) ⟨0⟩ ⟨0 + (bytesL pre).length⟩
      ⟨0 + ((bytesL pre).length + (bytesL (c :: cs)).length)⟩ = ys at key ⊢
    apply bytesL_inj
    rw [key]
    have hB : bytesL (pre ++ c :: cs ++ rest) = bytesL pre ++ bytesL (c :: cs) ++ bytesL rest := by
      rw [bytesL_append, bytesL_append]
    have h0 : charStartB (bytesL (c :: cs)) 0 = true := charStartB_zero _
    have h1 : charStartB (bytesL pre ++ bytesL (c :: cs) ++ bytesL rest) (bytesL pre).length = true := by
      have := charStartB_append_right (bytesL pre) (bytesL (c :: cs) ++ bytesL rest) 0
      rw [Nat.add_zero, ← List.append_assoc] at this
      rw [this, ← bytesL_append]; exact charStartB_zero _
    have h2 : (bytesL rest = [] ∨ charStartB (bytesL pre ++ bytesL (c :: cs) ++ bytesL rest)
        ((bytesL pre).length + (bytesL (c :: cs)).length) = true) := by
      by_cases hr : rest = []
      · left; rw [hr, bytesL_nil]
      · right
        have := charStartB_append_right (bytesL pre ++ bytesL (c :: cs)) (bytesL rest) 0
        rw [Nat.add_zero, List.length_append] at this
        rw [this]; exact charStartB_zero _
    rw [hB]
    generalize bytesL pre = P at *
    generalize bytesL (c :: cs) = M at *
    generalize bytesL rest = R at *
    have hM : 0 < M.length := by omega
    unfold exB endB
    have hn : ¬ ((P ++ M ++ R).length ≤ P.length) := by simp only [List.length_append]; omega
    simp only [hn, h1, false_or, Bool.false_eq_true, ↓reduceIte]
    rcases h2 with h2 | h2
    · subst h2
      have : ¬ (P.length + M.length < (P ++ M ++ []).length) := by simp
      simp only [this, false_and, ↓reduceIte, List.append_nil, List.length_append, List.length_nil]
      rw [List.drop_left' rfl]
      simp
    · have hd : List.drop P.length (P ++ M ++ R) = M ++ R := by
        rw [List.append_assoc, List.drop_left' rfl]
      rw [hd]
      by_cases hlt2 : P.length + M.length < (P ++ M ++ R).length
      · simp only [hlt2, h2, and_self, ↓reduceIte, Nat.add_sub_cancel_left, if_false]
        rw [List.take_append_of_le_length (Nat.le_refl _)]
        simp
      · have hR : R = [] := by
          apply List.length_eq_zero_iff.1; simp only [List.length_append] at hlt2; omega
        subst hR
        simp

end Correctness.Runtime.TSString
