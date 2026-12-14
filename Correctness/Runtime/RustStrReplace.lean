import Correctness.Runtime.RustStrSplit

namespace Correctness.Runtime.RustStrReplace
open Correctness.Runtime.RustStr Correctness.Runtime.RustStrSplit
open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

/-- The step of `String.Slice.replace`'s fold. -/
def F (s : Slice) (rep : String) : String → SearchStep s → String
  | sofar, .matched .. => sofar ++ ToSlice.toSlice rep
  | sofar, .rejected a b => sofar ++ s.slice! a b

theorem replace_eq (s pat rep : String) :
    s.replace pat rep =
      (Std.Iter.toList (ToForwardSearcher.toSearcher pat s.toSlice)).foldl (F s.toSlice rep) "" := by
  rw [String.replace, Slice.replace, ← Std.Iter.foldl_toList]
  rfl

theorem append_slice (a : String) (t : Slice) :
    (HAppend.hAppend a t : String) = a ++ t.copy := rfl

theorem F_matched {s : Slice} (rep acc : String) (a b : s.Pos) :
    F s rep acc (.matched a b) = acc ++ rep := by
  simp only [F]
  show (HAppend.hAppend acc (ToSlice.toSlice rep) : String) = _
  rw [append_slice]
  show acc ++ (rep.toSlice).copy = _
  rw [copy_toSlice]

theorem F_rejected {s : Slice} (rep acc : String) (a b : s.Pos) (h : a ≤ b) :
    F s rep acc (.rejected a b) = acc ++ (s.slice a b h).copy := by
  simp only [F]
  show (HAppend.hAppend acc (s.slice! a b) : String) = _
  rw [append_slice, ← Slice.slice_eq_slice! (h := h)]

theorem copy_slice_eq {s : Slice} {a b : s.Pos} {t1 X t3 : String} (h : a ≤ b)
    (ha : a.Splits t1 (X ++ t3)) (hb : b.Splits (t1 ++ X) t3) :
    (s.slice a b h).copy = X := by
  have e := Slice.copy_eq_copy_slice (s := s) (pos₁ := a) (pos₂ := b) (h := h)
  have h1 : (s.sliceTo a).copy = t1 := (ha.eq_left a.splits).symm
  have h3 : (s.sliceFrom b).copy = t3 := (hb.eq_right b.splits).symm
  rw [h1, h3, ha.eq_append] at e
  have := congrArg String.toList e
  simp only [String.toList_append, List.append_assoc] at this
  have := List.append_cancel_left this
  have := List.append_cancel_right (by simpa using this.symm : (s.slice a b h).copy.toList ++ t3.toList = X.toList ++ t3.toList)
  exact String.toList_inj.1 this


/-- No match inside `[p, en)`: the pieces' first one starts with the text up to `en`. -/
theorem skip {s : Slice} (pat rep : String) (hp : pat.toList ≠ []) (en : s.Pos) :
    ∀ (n : Nat) (p : s.Pos) (t1 X t4 : String), X.toList.length = n → p.Splits t1 (X ++ t4) →
      en.Splits (t1 ++ X) t4 → (∀ q, p ≤ q → q < en → ¬ MatchesAt pat q) →
      Rs pat rep hp (X ++ t4) = X ++ Rs pat rep hp t4 := by
  intro n
  induction n with
  | zero =>
    intro p t1 X t4 hn _ _ _
    have : X = "" := by
      apply String.toList_inj.1; simpa [List.length_eq_zero_iff] using hn
    subst this; simp
  | succ n ih =>
    intro p t1 X t4 hn hps hen hno
    obtain ⟨c, xs, hX⟩ : ∃ c xs, X.toList = c :: xs := by
      cases h : X.toList with
      | nil => simp [h] at hn
      | cons c xs => exact ⟨c, xs, rfl⟩
    obtain ⟨X', hX'def⟩ : ∃ X', X' = String.ofList xs := ⟨_, rfl⟩
    have hX' : X = String.singleton c ++ X' := by
      apply String.toList_inj.1; simp [hX, hX'def]
    have hps' : p.Splits t1 (String.singleton c ++ (X' ++ t4)) := by
      rw [hX', String.append_assoc] at hps; exact hps
    have hnext := Slice.Pos.Splits.next hps'
    have hlt : p < p.next (by
        intro h; have := (hps'.eq_endPos_iff).1 h
        have := congrArg String.toList this; simp at this) := Slice.Pos.lt_next
    have hle : p.next (by
        intro h; have := (hps'.eq_endPos_iff).1 h
        have := congrArg String.toList this; simp at this) ≤ en := by
      rw [Slice.Pos.Splits.le_iff_exists_eq_append hnext hen]
      refine ⟨X', ?_, rfl⟩
      rw [hX', String.append_assoc]
    have hpe : p < en := Std.lt_of_lt_of_le hlt hle
    have hnm : ¬ pat.toList <+: c :: (X' ++ t4).toList := by
      rintro ⟨w, hw⟩
      apply hno p (Std.le_refl _) hpe
      rw [ForwardStringSearcher.matchesAt_iff_splits]
      refine ⟨t1, String.ofList w, ?_⟩
      have : String.singleton c ++ (X' ++ t4) = pat ++ String.ofList w := by
        apply String.toList_inj.1
        simp only [String.toList_append, String.toList_singleton, String.toList_ofList]
        rw [hw]; simp [String.toList_append]
      rw [← this]; exact hps'
    have e1 : X ++ t4 = String.singleton c ++ (X' ++ t4) := by rw [hX', String.append_assoc]
    rw [e1, Rs_cons pat rep hp c _ hnm]
    have hen' : en.Splits ((t1 ++ String.singleton c) ++ X') t4 := by
      rw [hX', ← String.append_assoc] at hen; exact hen
    have := ih _ _ X' t4 (by simp [hX'def]; simpa [hX] using hn) hnext hen'
      (fun q hq hq' => hno q (Std.le_trans Slice.Pos.le_next hq) hq')
    rw [this, hX', String.append_assoc]


theorem fold_valid {s : Slice} (pat rep : String) (hp : pat.toList ≠ []) :
    ∀ (pos : s.Pos) (l : List (SearchStep s)), IsValidSearchFrom pat pos l →
      ∀ (t1 t2 : String), pos.Splits t1 t2 → ∀ acc, l.foldl (F s rep) acc = acc ++ Rs pat rep hp t2 := by
  intro pos l h
  induction h with
  | endPos =>
    intro t1 t2 hs acc
    have : t2 = "" := (Slice.Pos.Splits.eq_endPos_iff hs).1 rfl
    subst this
    have : Rs pat rep hp "" = "" := by
      unfold Rs; rw [String.toList_empty, spGo_nil_noprefix]; simp
    rw [this]; simp
  | @matched l st en hm hl ih =>
    intro t1 t2 hs acc
    obtain ⟨u1, u2, h1, h2⟩ := (ForwardStringSearcher.isLongestMatchAt_iff_splits).1 hm
    have e2 : t2 = pat ++ u2 := hs.eq_right h1
    subst e2
    simp only [List.foldl_cons]
    rw [F_matched, ih _ _ h2, Rs_match]
    simp [String.append_assoc]
  | @mismatched l st en hlt hno hl ih =>
    intro t1 t2 hs acc
    have hle : st ≤ en := Std.le_of_lt hlt
    obtain ⟨X, h3, h4⟩ := (Slice.Pos.Splits.le_iff_exists_eq_append hs en.splits).1 hle
    have hs2 : st.Splits t1 (X ++ (s.sliceFrom en).copy) := by rw [← h4]; exact hs
    have hen : en.Splits (t1 ++ X) (s.sliceFrom en).copy := by rw [← h3]; exact en.splits
    simp only [List.foldl_cons]
    rw [F_rejected _ _ _ _ hle, copy_slice_eq hle hs2 hen]
    have hsk := skip pat rep hp en X.toList.length st t1 X _ rfl hs2 hen hno
    rw [ih _ _ (h3 ▸ en.splits) _, h4, hsk]
    simp [String.append_assoc]


theorem replace_nonempty (s pat rep : String) (hp : pat.toList ≠ []) :
    s.replace pat rep = Rs pat rep hp s := by
  have hpe : pat ≠ "" := fun h => hp (by simp [h])
  rw [replace_eq]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpe).isValidSearchFrom_toList s.toSlice
  have hs : s.toSlice.startPos.Splits "" s := by
    simpa [copy_toSlice] using Slice.splits_startPos s.toSlice
  rw [fold_valid pat rep hp _ _ hv "" s hs]
  simp

/-- `str::replace` with an empty pattern: the replacement before every character and at the end. -/
def E (rep t : String) : String := t.toList.foldr (fun c a => rep ++ String.singleton c ++ a) rep

theorem fold_empty {s : Slice} (rep : String) : ∀ (n : Nat) (pos : s.Pos) (t1 t2 : String),
    t2.toList.length = n → pos.Splits t1 t2 → ∀ acc,
    (Std.Iter.mk (.emptyBefore pos : ForwardSliceSearcher s)).toList.foldl (F s rep) acc =
      acc ++ E rep t2 := by
  intro n
  induction n with
  | zero =>
    intro pos t1 t2 hn hs acc
    have : t2 = "" := String.toList_inj.1 (by simpa [List.length_eq_zero_iff] using hn)
    subst this
    have hend : pos = s.endPos := (Slice.Pos.Splits.eq_endPos_iff hs).2 rfl
    rw [ForwardSliceSearcher.toList_emptyBefore_eq, dif_pos hend]
    simp [F_matched, E]
  | succ n ih =>
    intro pos t1 t2 hn hs acc
    obtain ⟨c, xs, hX⟩ : ∃ c xs, t2.toList = c :: xs := by
      cases h : t2.toList with
      | nil => simp [h] at hn
      | cons c xs => exact ⟨c, xs, rfl⟩
    obtain ⟨t3, ht3⟩ : ∃ t3, t3 = String.ofList xs := ⟨_, rfl⟩
    have ht2 : t2 = String.singleton c ++ t3 := by
      apply String.toList_inj.1; simp [hX, ht3]
    have hs' : pos.Splits t1 (String.singleton c ++ t3) := by rw [← ht2]; exact hs
    have hne : pos ≠ s.endPos := by
      intro h; have := (Slice.Pos.Splits.eq_endPos_iff hs).1 h
      rw [this] at hX; simp at hX
    have hnext := Slice.Pos.Splits.next hs'
    have hle : pos ≤ pos.next hne := Slice.Pos.le_next
    rw [ForwardSliceSearcher.toList_emptyBefore_eq, dif_neg hne,
      ForwardSliceSearcher.toList_emptyAt_eq s pos hne]
    simp only [List.foldl_cons]
    rw [F_matched, F_rejected _ _ _ _ hle, copy_slice_eq hle hs' hnext,
      ih _ _ t3 (by simp [ht3]; simpa [hX] using hn) hnext]
    have hE : E rep t2 = rep ++ String.singleton c ++ E rep t3 := by
      unfold E; rw [ht2]; simp [String.toList_append]
    rw [hE]; simp only [String.append_assoc]


theorem replace_empty (s rep : String) : s.replace "" rep = E rep s := by
  rw [replace_eq, ForwardStringSearcher.toSearcher_empty]
  have hs : s.toSlice.startPos.Splits "" s := by
    simpa [copy_toSlice] using Slice.splits_startPos s.toSlice
  rw [fold_empty rep _ _ "" s rfl hs ""]
  simp

/-- std's `str::replace(&str, &str)`: the pieces of `str::split` joined with the replacement, and
for an empty pattern the replacement around every character. -/
-- model: `str::replace` puts the replacement at every `match_indices` match (leftmost, non-overlapping; an empty pattern matches before every character and at the end, as documented).
def hReplace (s p r : String) : String :=
  if h : p.toList = [] then E r s else Rs p r h s

/- source: runtime/rs/rt.rs
pub fn str_replace(s: &str, p: &str, r: &str) -> String {
    s.replace(p, r)
}
-/
def strReplace (s p r : String) : String := hReplace s p r

theorem strReplace_spec (s p r : String) : strReplace s p r = String.replace s p r := by
  unfold strReplace hReplace
  by_cases h : p.toList = []
  · have : p = "" := by rw [← String.ofList_toList (s := p), h]
    subst this
    simp [replace_empty]
  · rw [dif_neg h, replace_nonempty s p r h]

end Correctness.Runtime.RustStrReplace
