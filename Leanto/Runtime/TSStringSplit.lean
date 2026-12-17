import Leanto.Runtime.TSStringFindStr
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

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

/-! ## Lean's `String.splitOnAux` is `spl` -/

theorem ofList_extract_mid (pre mid rest : List Char) :
    String.Pos.Raw.extract (String.ofList (pre ++ mid ++ rest)) ⟨(bytesL pre).length⟩
      ⟨(bytesL pre).length + (bytesL mid).length⟩ = String.ofList mid := by
  have := extract_mid pre mid rest
  exact String.ofList_toList.symm.trans (congrArg String.ofList this)

theorem bl_snoc (X : List Char) (c : Char) : (bytesL (X ++ [c])).length = (bytesL X).length + c.utf8Size := by
  rw [bytesL_append, List.length_append, bytesL_cons', bytesL_nil, List.append_nil, encBytes_length]

theorem bl_pos (xs : List Char) (h : xs ≠ []) : 0 < (bytesL xs).length := by
  cases xs with
  | nil => exact absurd rfl h
  | cons c cs => rw [bytesL_cons', List.length_append, encBytes_length]; have := Char.utf8Size_pos c; omega

theorem splitAux (ps : List Char) (hps : ps ≠ []) : ∀ (n : Nat) (A u m m' t : List Char) (r : List String),
    ps = m ++ m' → m' ≠ [] →
    (m.length + t.length) * (ps.length + 1) + (ps.length - m.length) < n →
    String.splitOnAux (String.ofList (A ++ u ++ m ++ t)) (String.ofList ps) ⟨(bytesL A).length⟩
      ⟨(bytesL (A ++ u ++ m)).length⟩ ⟨(bytesL m).length⟩ r =
    r.reverse ++ (spl ps u.reverse (m ++ t)).map String.ofList := by
  intro n
  induction n with
  | zero => intro A u m m' t r _ _ h; omega
  | succ n ih =>
    intro A u m m' t r hps' hm' hn
    rw [String.splitOnAux]
    cases t with
    | nil =>
      have hend : (⟨(bytesL (A ++ u ++ m)).length⟩ : String.Pos.Raw).atEnd (String.ofList (A ++ u ++ m ++ [])) = true := by
        show decide _ = true
        simp [size_ofList, bytesL_append]
      rw [hend]
      simp only [↓reduceIte]
      have hlen : m.length < ps.length := by
        rw [hps']; cases m' with
        | nil => exact absurd rfl hm'
        | cons => simp
      simp only [List.append_nil]
      rw [spl_short ps m u.reverse hlen]
      have := ofList_extract_mid A (u ++ m) []
      simp only [List.append_nil, List.append_assoc] at this ⊢
      have e1 : (bytesL (A ++ (u ++ m))).length = (bytesL A).length + (bytesL (u ++ m)).length := by
        rw [bytesL_append, List.length_append]
      rw [e1, this]
      simp
    | cons c t' =>
      obtain ⟨x, m1, hm1⟩ : ∃ x m1, m' = x :: m1 := by
        cases m' with
        | nil => exact absurd rfl hm'
        | cons x m1 => exact ⟨x, m1, rfl⟩
      subst hm1
      have hcs := char_at_boundary (A ++ u ++ m) c t'
      have hcx := char_at_boundary m x m1
      have hsz : (String.ofList (A ++ u ++ m ++ c :: t')).utf8ByteSize = (bytesL (A ++ u ++ m)).length + (bytesL (c :: t')).length := by
        rw [size_ofList, bytesL_append, List.length_append]
      have hnend : (⟨(bytesL (A ++ u ++ m)).length⟩ : String.Pos.Raw).atEnd (String.ofList (A ++ u ++ m ++ c :: t')) = false := by
        show decide _ = false
        rw [hsz]
        have : 0 < (bytesL (c :: t')).length := by
          rw [bytesL_cons', List.length_append, encBytes_length]; have := Char.utf8Size_pos c; omega
        simp; omega
      rw [hnend]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hgs : String.Pos.Raw.get (String.ofList (A ++ u ++ m ++ c :: t')) ⟨(bytesL (A ++ u ++ m)).length⟩ = c := hcs.2.2
      have hgp : String.Pos.Raw.get (String.ofList ps) ⟨(bytesL m).length⟩ = x := by
        rw [hps']; exact hcx.2.2
      rw [hgs, hgp]
      by_cases hcx' : c = x
      · subst hcx'
        simp only [beq_self_eq_true, ↓reduceIte]
        have hn1 : String.Pos.Raw.next (String.ofList (A ++ u ++ m ++ c :: t')) ⟨(bytesL (A ++ u ++ m)).length⟩
            = ⟨(bytesL (A ++ u ++ (m ++ [c]))).length⟩ := by
          unfold String.Pos.Raw.next
          rw [hgs, ← List.append_assoc (A ++ u), bl_snoc]; rfl
        have hn2 : String.Pos.Raw.next (String.ofList ps) ⟨(bytesL m).length⟩ = ⟨(bytesL (m ++ [c])).length⟩ := by
          unfold String.Pos.Raw.next
          rw [hgp, bl_snoc]; rfl
        rw [hn1, hn2]
        have hxs : A ++ u ++ m ++ c :: t' = A ++ u ++ (m ++ [c]) ++ t' := by simp
        by_cases hm1 : m1 = []
        · subst hm1
          have hat : String.Pos.Raw.atEnd (String.ofList ps) ⟨(bytesL (m ++ [c])).length⟩ = true := by
            show decide _ = true
            rw [size_ofList, hps']; simp
          rw [hat]
          simp only [↓reduceIte]
          have hpl : (bytesL (m ++ [c])).length = (bytesL ps).length := by rw [hps']
          have hne : ps ≠ [] := hps
          -- the part before the match
          have hex := ofList_extract_mid A u (m ++ [c] ++ t')
          have hun : (⟨(bytesL (A ++ u ++ (m ++ [c]))).length⟩ : String.Pos.Raw).unoffsetBy ⟨(bytesL (m ++ [c])).length⟩
              = ⟨(bytesL A).length + (bytesL u).length⟩ := by
            show (⟨_ - _⟩ : String.Pos.Raw) = _
            congr 1
            simp only [bytesL_append, List.length_append]; omega
          rw [hun]
          have hxs' : A ++ u ++ m ++ c :: t' = (A ++ u ++ ps) ++ [] ++ [] ++ t' := by
            rw [hps']; simp
          have hxs'' : A ++ u ++ m ++ c :: t' = A ++ u ++ (m ++ c :: t') := by simp
          rw [hxs'']
          have hex2 : String.Pos.Raw.extract (String.ofList (A ++ u ++ (m ++ c :: t'))) ⟨(bytesL A).length⟩
              ⟨(bytesL A).length + (bytesL u).length⟩ = String.ofList u := by
            have e : A ++ u ++ (m ++ [c] ++ t') = A ++ u ++ (m ++ c :: t') := by simp
            rw [e] at hex
            exact hex
          rw [hex2]
          have hA : A ++ u ++ ps = A ++ u ++ (m ++ [c]) := by rw [hps']
          have hl : ps.length = m.length + 1 := by rw [hps']; simp
          have key := ih (A ++ u ++ ps) [] [] ps t' (String.ofList u :: r) (by simp) hps (by
            simp only [List.length_nil, Nat.zero_add, Nat.sub_zero]
            simp only [List.length_cons] at hn
            have h3 : t'.length * (ps.length + 1) + (ps.length) < (m.length + (t'.length + 1)) * (ps.length + 1) + (ps.length - m.length) := by
              have : (m.length + (t'.length + 1)) * (ps.length + 1) = t'.length * (ps.length + 1) + (m.length + 1) * (ps.length + 1) := by
                rw [← Nat.add_mul]; congr 1; omega
              rw [this]
              have : (m.length + 1) * (ps.length + 1) ≥ ps.length + 1 := Nat.le_mul_of_pos_left _ (by omega)
              omega
            omega)
          have e1 : A ++ u ++ ps ++ [] ++ [] ++ t' = A ++ u ++ (m ++ c :: t') := by rw [hps']; simp
          rw [e1, hA, List.append_nil, List.append_nil] at key
          rw [bytesL_nil, List.length_nil] at key
          have hsp : m ++ c :: t' = ps ++ t' := by rw [hps']; simp
          have hspl : spl ps u.reverse (m ++ c :: t') = u :: spl ps [] t' := by
            rw [hsp, spl_hit ps t' _ hps, List.reverse_reverse]
          rw [hspl]
          show String.splitOnAux _ _ _ _ ⟨0⟩ _ = _
          rw [key]
          simp
        · have hat : String.Pos.Raw.atEnd (String.ofList ps) ⟨(bytesL (m ++ [c])).length⟩ = false := by
            show decide _ = false
            have := bl_pos m1 hm1
            rw [bl_snoc, size_ofList, hps', bytesL_append, bytesL_cons', List.length_append, List.length_append, encBytes_length]
            have h2 : 0 < (bytesL m1).length := this
            simp only [ge_iff_le, decide_eq_false_iff_not, Nat.not_le]
            omega
          rw [hat]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hxs]
          have := ih A u (m ++ [c]) m1 t' r (by rw [hps']; simp) hm1 (by
            have e : ((m ++ [c]).length + t'.length) = (m.length + (c :: t').length) := by simp; omega
            have hl : ps.length = m.length + 1 + m1.length := by rw [hps']; simp; omega
            have h1 : 0 < m1.length := List.length_pos_iff.2 hm1
            rw [e]
            simp only [List.length_append, List.length_cons, List.length_nil]
            simp only [List.length_cons] at hn
            omega)
          rw [this]
          have : m ++ c :: t' = (m ++ [c]) ++ t' := by simp
          rw [this]
      · have hne : (c == x) = false := by simpa using hcx'
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨x0, w', hw⟩ : ∃ x0 w', m ++ c :: t' = x0 :: w' ∧ (m = [] ∨ ∃ m2, m = x0 :: m2) := by
          cases m with
          | nil => exact ⟨c, t', rfl, Or.inl rfl⟩
          | cons y m2 => exact ⟨y, m2 ++ c :: t', rfl, Or.inr ⟨m2, rfl⟩⟩
        obtain ⟨hw1, hw2⟩ := hw
        have hxs : A ++ u ++ m ++ c :: t' = A ++ u ++ x0 :: w' := by
          rw [← hw1]; simp
        have hch := char_at_boundary (A ++ u) x0 w'
        have hun : (⟨(bytesL (A ++ u ++ m)).length⟩ : String.Pos.Raw).unoffsetBy ⟨(bytesL m).length⟩
            = ⟨(bytesL (A ++ u)).length⟩ := by
          show (⟨_ - _⟩ : String.Pos.Raw) = _
          congr 1
          simp only [bytesL_append, List.length_append]; omega
        rw [hun]
        have hnx : String.Pos.Raw.next (String.ofList (A ++ u ++ m ++ c :: t')) ⟨(bytesL (A ++ u)).length⟩
            = ⟨(bytesL (A ++ (u ++ [x0]) ++ [])).length⟩ := by
          unfold String.Pos.Raw.next
          rw [hxs, hch.2.2]
          rw [List.append_nil, ← List.append_assoc, bl_snoc]; rfl
        rw [hnx]
        have hnp : ¬ (ps ≠ [] ∧ ps.isPrefixOf (x0 :: w') = true) := by
          rintro ⟨-, hp⟩
          have hpre := List.isPrefixOf_iff_prefix.1 hp
          rw [← hw1, hps'] at hpre
          have := (List.prefix_append_right_inj m).1 hpre
          rw [List.cons_prefix_cons] at this
          exact hcx' this.1.symm
        have hspl : spl ps u.reverse (m ++ c :: t') = spl ps (u ++ [x0]).reverse ([] ++ w') := by
          rw [hw1, spl_miss ps x0 w' _ hnp]; simp
        rw [hspl]
        have hl : ps.length = m.length + 1 + m1.length := by rw [hps']; simp; omega
        have key := ih A (u ++ [x0]) [] ps w' r (by simp) hps (by
          have hlw : w'.length = m.length + t'.length := by
            have := congrArg List.length hw1
            simp only [List.length_append, List.length_cons] at this; omega
          have e : (m.length + (t'.length + 1)) * (ps.length + 1) =
              (m.length + t'.length) * (ps.length + 1) + (ps.length + 1) := by
            rw [show m.length + (t'.length + 1) = (m.length + t'.length) + 1 by omega, Nat.add_mul, Nat.one_mul]
          simp only [List.length_cons] at hn
          rw [e] at hn
          simp only [List.length_nil, Nat.zero_add, Nat.sub_zero, hlw]
          omega)
        have e1 : A ++ (u ++ [x0]) ++ [] ++ w' = A ++ u ++ x0 :: w' := by simp
        rw [e1, bytesL_nil, List.length_nil] at key
        rw [hxs]
        show String.splitOnAux _ _ _ _ ⟨0⟩ _ = _
        rw [key]


/-! ## `splitOn` -/

theorem spl_acc (ps : List Char) (hne : ps ≠ []) : ∀ (w acc : List Char),
    (splitFirst ps w = none → spl ps acc w = [acc.reverse ++ w]) ∧
    (∀ mid rest, splitFirst ps w = some mid → w = mid ++ ps ++ rest →
      spl ps acc w = (acc.reverse ++ mid) :: spl ps [] rest)
  | [], acc => by
    have h0 : splitFirst ps [] = none := by simp [splitFirst, hne]
    refine ⟨fun _ => spl_short ps [] acc (List.length_pos_iff.2 hne), fun mid rest h => ?_⟩
    rw [h0] at h; cases h
  | c :: w', acc => by
    by_cases hp : ps.isPrefixOf (c :: w') = true
    · have hs : splitFirst ps (c :: w') = some [] := by simp [splitFirst, hp]
      refine ⟨fun h => (by rw [hs] at h; cases h), fun mid rest h hw => ?_⟩
      rw [hs] at h
      have hm : mid = [] := (Option.some.inj h).symm
      subst hm
      have hpre := List.isPrefixOf_iff_prefix.1 hp
      obtain ⟨t, ht⟩ := hpre
      rw [List.nil_append] at hw
      have : c :: w' = ps ++ rest := hw
      rw [this, spl_hit ps rest acc hne]; simp
    · have hs : splitFirst ps (c :: w') = (splitFirst ps w').map (c :: ·) := by simp [splitFirst, hp]
      have hnp : ¬ (ps ≠ [] ∧ ps.isPrefixOf (c :: w') = true) := fun h => hp h.2
      obtain ⟨ih1, ih2⟩ := spl_acc ps hne w' (c :: acc)
      refine ⟨fun h => ?_, fun mid rest h hw => ?_⟩
      · rw [hs] at h
        have h' : splitFirst ps w' = none := by
          cases e : splitFirst ps w' with
          | none => rfl
          | some m => rw [e] at h; simp at h
        rw [spl_miss ps c w' acc hnp, ih1 h']; simp
      · rw [hs] at h
        cases e : splitFirst ps w' with
        | none => rw [e] at h; simp at h
        | some m =>
          rw [e] at h
          have hm : c :: m = mid := Option.some.inj h
          subst hm
          have hw' : w' = m ++ ps ++ rest := by simpa using hw
          rw [spl_miss ps c w' acc hnp, ih2 m rest e hw']; simp


/-- -- model: `s.split(sep)` for a non-empty string separator and non-empty `s` (ECMA-262
`String.prototype.split`, 22.1.3.23, steps 14-19: `i = 0`, `j = StringIndexOf(S, R, 0)`; while `j`
is found, push `S[i..j]`, `i = j + |R|`, `j = StringIndexOf(S, R, i)`; push `S[i..]`). `f` bounds
the number of pieces. -/
def jsSplit (A R : Units) : Nat → Nat → List Units
  | 0, i => [A.drop i]
  | f + 1, i =>
    match jsIndexOf A R i with
    | none => [A.drop i]
    | some j => (A.drop i).take (j - i) :: jsSplit A R f (j + R.length)

theorem splitFirst_split (ps : List Char) : ∀ (cs mid : List Char), splitFirst ps cs = some mid →
    ∃ rest, cs = mid ++ ps ++ rest
  | [], mid, h => by
    simp only [splitFirst] at h
    split at h
    · rename_i hp; simp at h; subst h; subst hp; exact ⟨[], rfl⟩
    · simp at h
  | c :: cs, mid, h => by
    simp only [splitFirst] at h
    split at h
    · rename_i hp
      simp at h; subst h
      obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hp
      exact ⟨t, by rw [List.nil_append]; exact ht.symm⟩
    · cases hs : splitFirst ps cs with
      | none => simp [hs] at h
      | some m =>
        simp [hs] at h
        obtain ⟨rest, hr⟩ := splitFirst_split ps cs m hs
        exact ⟨rest, by rw [← h, hr]; rfl⟩

theorem jsSplit_eq (ps : List Char) (hne : ps ≠ []) : ∀ (f : Nat) (pre cs : List Char),
    (enc cs).length < f →
    jsSplit (enc (pre ++ cs)) (enc ps) f (enc pre).length = (spl ps [] cs).map enc := by
  intro f
  induction f with
  | zero => intro pre cs h; omega
  | succ f ih =>
    intro pre cs hf
    have hlenA : (enc (pre ++ cs)).length = (enc pre).length + (enc cs).length := by
      rw [enc_append, List.length_append]
    have hscan := scan_eq ps cs pre ((enc (pre ++ cs)).length + 1 - (enc pre).length) rfl
    have hmin : min (enc pre).length (enc (pre ++ cs)).length = (enc pre).length := by omega
    unfold jsSplit jsIndexOf
    rw [hmin, hscan]
    obtain ⟨h1, h2⟩ := spl_acc ps hne cs []
    cases hs : splitFirst ps cs with
    | none =>
      rw [h1 hs]
      simp only [Option.map_none]
      rw [enc_append, List.drop_left' rfl]
      simp
    | some mid =>
      obtain ⟨rest, hrest⟩ := splitFirst_split ps cs mid hs
      rw [h2 mid rest hs hrest]
      simp only [Option.map_some, List.map_cons, List.reverse_nil, List.nil_append]
      subst hrest
      have e1 : pre ++ (mid ++ ps ++ rest) = (pre ++ mid ++ ps) ++ rest := by simp
      have hl : (enc (pre ++ mid ++ ps)).length = (enc pre).length + (enc mid).length + (enc ps).length := by
        simp only [enc_append, List.length_append]
      have hpos : 0 < (enc ps).length := by
        cases ps with
        | nil => exact absurd rfl hne
        | cons c cs => exact enc_length_pos c cs
      have hf' : (enc rest).length < f := by
        have : (enc (mid ++ ps ++ rest)).length = (enc mid).length + (enc ps).length + (enc rest).length := by
          simp only [enc_append, List.length_append]
        omega
      have := ih (pre ++ mid ++ ps) rest hf'
      rw [e1, ← hl, this]
      congr 1
      rw [enc_append (pre ++ mid ++ ps) rest, enc_append (pre ++ mid) ps, enc_append pre mid]
      simp [List.append_assoc]

/-- Lean's `String.splitOn` with a non-empty separator is `spl`. -/
theorem splitOn_spl (xs ps : List Char) (hne : ps ≠ []) :
    String.splitOn (String.ofList xs) (String.ofList ps) = (spl ps [] xs).map String.ofList := by
  have hb : (String.ofList ps == "") = false := by
    cases h : (String.ofList ps == "") with
    | false => rfl
    | true =>
      exfalso
      have := eq_of_beq h
      have h2 := congrArg String.toList this
      simp at h2
      exact hne h2
  unfold String.splitOn
  rw [hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have := splitAux ps hne ((xs.length + 1) * (ps.length + 1) + ps.length + 1) [] [] [] ps xs [] (by simp) hne
    (by
      have e : (xs.length + 1) * (ps.length + 1) = xs.length * (ps.length + 1) + (ps.length + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      simp only [List.length_nil, Nat.zero_add, Nat.sub_zero]
      omega)
  simpa [bytesL_nil] using this

/- source: runtime/ts/runtime.ts
export function splitOn(s: string, sep: string): readonly string[] {
  return sep === "" ? [s] : s.split(sep);
}
-/
/-- `splitOn` as the runtime runs it: an empty separator gives `[s]`, else `s.split(sep)` (the
model above, with `|s| + 1` as the bound on pieces: a piece ends at a distinct match). -/
def splitOn (A R : Units) : List Units := if R = [] then [A] else jsSplit A R (A.length + 1) 0

/-- `splitOn` is Lean's `String.splitOn`, for every string and separator. -/
theorem splitOn_correct (xs ps : List Char) :
    splitOn (enc xs) (enc ps) =
      (String.splitOn (String.ofList xs) (String.ofList ps)).map fun s => enc s.toList := by
  by_cases hne : ps = []
  · subst hne
    have : (String.ofList ([] : List Char) == "") = true := by decide
    unfold String.splitOn
    rw [this]
    simp [splitOn, enc_nil_eq]
  · have hR : enc ps ≠ [] := by
      cases ps with
      | nil => exact absurd rfl hne
      | cons c cs => intro h; have := enc_length_pos c cs; rw [h] at this; simp at this
    unfold splitOn
    simp only [hR, ↓reduceIte]
    rw [splitOn_spl xs ps hne]
    have := jsSplit_eq ps hne ((enc xs).length + 1) [] xs (by omega)
    simp only [List.nil_append, enc_nil_eq, List.length_nil] at this
    rw [this]
    simp [Function.comp_def]


end Correctness.Runtime.TSString
