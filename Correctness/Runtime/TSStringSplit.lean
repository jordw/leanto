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

/-! ## The list-level spec of `splitOn`: the leftmost non-overlapping occurrences -/

/-- `acc` (reversed) is the part being built; `w` is what is left. At each position, if the
pattern is a prefix of what is left it ends the part and is skipped, else the next character
joins the part. -/
def spl (ps : List Char) (acc w : List Char) : List (List Char) :=
  if h : ps ≠ [] ∧ ps.isPrefixOf w = true then acc.reverse :: spl ps [] (w.drop ps.length)
  else match w with
    | [] => [acc.reverse]
    | c :: w' => spl ps (c :: acc) w'
termination_by w.length
decreasing_by
  · obtain ⟨hne, hp⟩ := h
    have h1 := (List.isPrefixOf_iff_prefix.1 hp).length_le
    have h2 : 0 < ps.length := List.length_pos_iff.2 hne
    simp only [List.length_drop]; omega
  · simp

theorem spl_short (ps : List Char) : ∀ (w acc : List Char), w.length < ps.length →
    spl ps acc w = [acc.reverse ++ w]
  | [], acc, _ => by
    rw [spl]; simp
  | c :: w', acc, h => by
    rw [spl]
    have : ¬ (ps ≠ [] ∧ ps.isPrefixOf (c :: w') = true) := by
      rintro ⟨-, hp⟩
      have := (List.isPrefixOf_iff_prefix.1 hp).length_le
      simp only [List.length_cons] at this h; omega
    simp only [this, ↓reduceDIte]
    rw [spl_short ps w' (c :: acc) (by simp at h; omega)]
    simp

theorem spl_hit (ps t acc : List Char) (hne : ps ≠ []) :
    spl ps acc (ps ++ t) = acc.reverse :: spl ps [] t := by
  rw [spl]
  have : ps ≠ [] ∧ ps.isPrefixOf (ps ++ t) = true :=
    ⟨hne, List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)⟩
  rw [dif_pos this, List.drop_left' rfl]

theorem spl_miss (ps : List Char) (c : Char) (w acc : List Char)
    (h : ¬ (ps ≠ [] ∧ ps.isPrefixOf (c :: w) = true)) :
    spl ps acc (c :: w) = spl ps (c :: acc) w := by
  rw [spl]; simp only [h, ↓reduceDIte]

end Correctness.Runtime.TSString
