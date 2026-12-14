import Correctness.Runtime.RustStr

/-!
# Rust runtime: `str_split_on` equals `String.splitOn` (link 4, proofs-0.8)

`str_split_on` is `s.split(sep)` for a non-empty `sep`. The host clause (`-- model:`) is std's
documented meaning of `str::split(&str)`: the pieces between the leftmost, non-overlapping
occurrences of the pattern, scanning left to right. It is written over characters; a UTF-8
pattern can only match at character boundaries, so this is the byte-level meaning.
-/

namespace Correctness.Runtime.RustStrSplit
open Correctness.Runtime.RustStr

/-- The pieces of `l` between leftmost non-overlapping occurrences of `pat` (a nonempty list),
`acc` (reversed) being the piece so far. -/
def spGo (pat : List Char) (hp : pat ≠ []) (acc l : List Char) : List (List Char) :=
  if h : pat <+: l then acc.reverse :: spGo pat hp [] (l.drop pat.length)
  else match l with
    | [] => [acc.reverse]
    | c :: t => spGo pat hp (c :: acc) t
termination_by l.length
decreasing_by
  · have h1 : pat.length ≤ l.length := h.length_le
    have h2 : 0 < pat.length := List.length_pos_iff.2 hp
    simp only [List.length_drop]; omega
  · simp

theorem spGo_nil_noprefix (pat : List Char) (hp : pat ≠ []) (acc : List Char) :
    spGo pat hp acc [] = [acc.reverse] := by
  rw [spGo]
  have : ¬ pat <+: ([] : List Char) := by
    intro h; exact hp (List.prefix_nil.1 h)
  simp [this]

/-- Characters are taken one at a time while the pattern does not start here. -/
theorem spGo_step (pat : List Char) (hp : pat ≠ []) (acc : List Char) (c : Char) (t : List Char)
    (h : ¬ pat <+: c :: t) : spGo pat hp acc (c :: t) = spGo pat hp (c :: acc) t := by
  rw [spGo, dif_neg h]

theorem spGo_noprefix (pat : List Char) (hp : pat ≠ []) (M : List Char) (hM : M.length < pat.length) :
    ∀ (acc : List Char), spGo pat hp acc M = [acc.reverse ++ M] := by
  induction M with
  | nil => intro acc; simp [spGo_nil_noprefix]
  | cons c t ih =>
    intro acc
    have : ¬ pat <+: (c :: t) := fun h => by have := h.length_le; simp at this hM; omega
    rw [spGo_step pat hp acc c t this, ih (by simp at hM; omega)]
    simp

theorem spGo_match (pat : List Char) (hp : pat ≠ []) (acc l : List Char) (h : pat <+: l) :
    spGo pat hp acc l = acc.reverse :: spGo pat hp [] (l.drop pat.length) := by
  rw [spGo, dif_pos h]

/-- std's `str::split(&str)` on a nonempty pattern (model: the pieces between the leftmost
non-overlapping matches, left to right). -/
-- model: `str::split` with a `&str` pattern is `spGo`; justification: std's `StrSearcher` yields the leftmost non-overlapping matches in order and `split` returns the text between them (documented), and a valid UTF-8 pattern matches only at character boundaries.
def hSplit (s sep : String) (hp : sep.toList ≠ []) : List String :=
  (spGo sep.toList hp [] s.toList).map String.ofList

/-! ### Positions -/

theorem extract_mid (s : String) (A P T : List Char) (h : s.toList = A ++ P ++ T) :
    String.Pos.Raw.extract s ⟨sz A⟩ ⟨sz (A ++ P)⟩ = String.ofList P := by
  cases P with
  | nil =>
    simp only [List.append_nil, String.Pos.Raw.extract]
    simp
  | cons c P =>
    have hc := Char.utf8Size_pos c
    have hlt : sz A < sz (A ++ c :: P) := by simp [sz_append]; omega
    have hsz : sz s.toList = s.utf8ByteSize := (size_str s).symm
    have hall : sz s.toList = sz A + sz (c :: P) + sz T := by rw [h, sz_append, sz_append]
    show (if (⟨sz A⟩ : String.Pos.Raw).byteIdx ≥ (⟨sz (A ++ c :: P)⟩ : String.Pos.Raw).byteIdx then "" else
      String.ofList (String.Pos.Raw.extract.go₁ s.toList ⟨0⟩ ⟨sz A⟩ ⟨sz (A ++ c :: P)⟩)) = _
    simp only [Nat.not_le.2 hlt, ge_iff_le, if_false]
    have e : sz (A ++ c :: P) = sz A + sz (c :: P) := sz_append _ _
    have g1 := go1 s.toList 0 (sz A) (sz A + sz (c :: P)) (by simp; omega)
    simp only [Nat.zero_add] at g1
    rw [e, g1]
    have hb : bdy s.toList (sz A) = true := by
      rw [bdy_iff]; refine ⟨A.length, ?_⟩; rw [h, List.append_assoc, List.take_left']; rfl
    have hd : dropB s.toList (sz A) = (c :: P) ++ T := by
      rw [h, List.append_assoc]; exact dropB_append A _
    have hl : sz A < sz s.toList := by omega
    simp only [hb, hl, and_self, if_true, hd]
    have g2 := go2 ((c :: P) ++ T) (sz A) (sz (c :: P))
    rw [g2]
    have hb2 : bdy ((c :: P) ++ T) (sz (c :: P)) = true := by
      rw [bdy_iff]; refine ⟨(c :: P).length, ?_⟩; rw [List.take_left']; rfl
    have hle : sz (c :: P) ≤ sz ((c :: P) ++ T) := by rw [sz_append]; omega
    rw [if_pos ⟨hb2, hle⟩, takeB_append]


/-! ### `splitOnAux` -/

theorem next_pos (s : String) (A : List Char) (c : Char) (rest : List Char)
    (h : s.toList = A ++ c :: rest) :
    String.Pos.Raw.next s ⟨sz A⟩ = ⟨sz (A ++ [c])⟩ := by
  have := get_at s A (c :: rest) h (by simp)
  show (⟨sz A⟩ : String.Pos.Raw) + String.Pos.Raw.get s ⟨sz A⟩ = _
  rw [this]
  show (⟨sz A + c.utf8Size⟩ : String.Pos.Raw) = _
  simp [sz_append]

theorem atEnd_iff (s : String) (X Y : List Char) (h : s.toList = X ++ Y) :
    String.Pos.Raw.atEnd s ⟨sz X⟩ = decide (Y = []) := by
  have hsz : sz s.toList = s.utf8ByteSize := (size_str s).symm
  have : s.utf8ByteSize = sz X + sz Y := by rw [← hsz, h, sz_append]
  show decide (sz X ≥ s.utf8ByteSize) = _
  rw [this]
  cases Y with
  | nil => simp
  | cons c Y => have := Char.utf8Size_pos c; simp [sz_cons]; omega

theorem not_prefix_of_ne (M U' T' : List Char) (u c : Char) (h : u ≠ c) :
    ¬ (M ++ u :: U') <+: (M ++ c :: T') := by
  rintro ⟨w, hw⟩
  rw [List.append_assoc] at hw
  have := List.append_cancel_left hw
  simp at this
  exact h this.1

theorem splitAux (s sep : String) (hp : sep.toList ≠ []) :
    ∀ (a t : Nat) (A P M U T : List Char) (r : List String),
      M.length + T.length = a → T.length = t →
      s.toList = A ++ P ++ M ++ T → sep.toList = M ++ U → U ≠ [] →
      String.splitOnAux s sep ⟨sz A⟩ ⟨sz (A ++ P ++ M)⟩ ⟨sz M⟩ r =
        r.reverse ++ (spGo sep.toList hp P.reverse (M ++ T)).map String.ofList := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a iha =>
  intro t
  induction t using Nat.strongRecOn with
  | _ t iht =>
  intro A P M U T r hMT hT hs hsep hU
  rw [String.splitOnAux.eq_1]
  have hs' : s.toList = (A ++ P ++ M) ++ T := hs
  rw [atEnd_iff s (A ++ P ++ M) T hs']
  cases T with
  | nil =>
    simp only [decide_true, if_true]
    have e := extract_mid s A (P ++ M) [] (by simpa [List.append_assoc] using hs)
    simp only [List.append_assoc, List.append_nil]
    rw [e, spGo_noprefix sep.toList hp M (by
      have := congrArg List.length hsep
      simp at this; have := List.length_pos_iff.2 hU; omega)]
    simp
  | cons c T' =>
    simp only [List.cons_ne_nil, decide_false, Bool.false_eq_true, if_false]
    obtain ⟨u, U', rfl⟩ := List.exists_cons_of_ne_nil hU
    simp only [List.length_cons] at hMT hT
    have gi : String.Pos.Raw.get s ⟨sz (A ++ P ++ M)⟩ = c := get_at s _ (c :: T') hs' (by simp)
    have gj : String.Pos.Raw.get sep ⟨sz M⟩ = u := get_at sep M (u :: U') (by simpa using hsep) (by simp)
    rw [gi, gj]
    by_cases hc : c = u
    · subst hc
      have hn1 : String.Pos.Raw.next s ⟨sz (A ++ P ++ M)⟩ = ⟨sz (A ++ P ++ (M ++ [c]))⟩ := by
        rw [next_pos s (A ++ P ++ M) c T' hs']; simp [List.append_assoc]
      have hn2 : String.Pos.Raw.next sep ⟨sz M⟩ = ⟨sz (M ++ [c])⟩ :=
        next_pos sep M c U' (by simpa using hsep)
      simp only [beq_self_eq_true, if_true]
      simp only [hn1, hn2]
      have hae : String.Pos.Raw.atEnd sep ⟨sz (M ++ [c])⟩ = decide (U' = []) :=
        atEnd_iff sep (M ++ [c]) U' (by simpa using hsep)
      rw [hae]
      by_cases hU' : U' = []
      · subst hU'
        simp only [decide_true, if_true]
        have hsep' : sep.toList = M ++ [c] := by simpa using hsep
        have hu : (⟨sz (A ++ P ++ (M ++ [c]))⟩ : String.Pos.Raw).unoffsetBy ⟨sz (M ++ [c])⟩ = ⟨sz (A ++ P)⟩ := by
          show (⟨sz (A ++ P ++ (M ++ [c])) - sz (M ++ [c])⟩ : String.Pos.Raw) = _
          simp [sz_append]; omega
        have ex := extract_mid s A P (M ++ c :: T') (by simpa [List.append_assoc] using hs)
        have ih := iha (T'.length) (by omega) T'.length (A ++ P ++ (M ++ [c])) [] [] sep.toList T'
          (String.ofList P :: r) (by simp) rfl (by simpa [List.append_assoc] using hs) (by simp)
          (by simpa using hp)
        simp only [List.append_nil] at ih
        have e0 : (⟨sz ([] : List Char)⟩ : String.Pos.Raw) = 0 := rfl
        rw [e0] at ih
        rw [hu, ex, ih]
        have hpre : sep.toList <+: M ++ c :: T' := ⟨T', by rw [hsep']; simp⟩
        rw [spGo_match _ hp _ _ hpre]
        have : (M ++ c :: T').drop sep.toList.length = T' := by
          rw [hsep']; simp
        rw [this]
        simp
      · simp only [decide_eq_false hU', Bool.false_eq_true, if_false]
        have ih := iht (T'.length) (by omega) A P (M ++ [c]) U' T' r
          (by simp; omega) rfl (by simpa [List.append_assoc] using hs) (by simpa using hsep) hU'
        rw [ih]
        simp
    · simp only [beq_iff_eq, hc, if_false]
      have hu0 : (⟨sz (A ++ P ++ M)⟩ : String.Pos.Raw).unoffsetBy ⟨sz M⟩ = ⟨sz (A ++ P)⟩ := by
        show (⟨sz (A ++ P ++ M) - sz M⟩ : String.Pos.Raw) = _
        simp [sz_append]; omega
      obtain ⟨m, rest, hL, hlen⟩ : ∃ m rest, M ++ c :: T' = m :: rest ∧ rest.length = M.length + T'.length := by
        cases M with
        | nil => exact ⟨c, T', rfl, by simp⟩
        | cons m0 M1 => exact ⟨m0, M1 ++ c :: T', rfl, by simp; omega⟩
      have hsl : s.toList = (A ++ P) ++ m :: rest := by
        rw [← hL]; simpa [List.append_assoc] using hs
      have hn : String.Pos.Raw.next s ⟨sz (A ++ P)⟩ = ⟨sz (A ++ P ++ [m])⟩ := next_pos s (A ++ P) m rest hsl
      have hnp : ¬ sep.toList <+: m :: rest := by
        rw [← hL, hsep]; exact not_prefix_of_ne M U' T' u c (fun h => hc h.symm)
      have ih := iha rest.length (by omega) rest.length A (P ++ [m]) [] sep.toList rest r
        (by simp) rfl (by rw [hsl]; simp) (by simp) hp
      simp only [List.append_nil, List.append_assoc] at ih
      have e0 : (⟨sz ([] : List Char)⟩ : String.Pos.Raw) = 0 := rfl
      rw [e0] at ih
      rw [hu0, hn]
      simp only [List.append_assoc] at ih ⊢
      rw [ih, hL, spGo_step sep.toList hp P.reverse m rest hnp]
      simp

/- source: runtime/rs/rt.rs
pub fn str_split_on(s: &str, sep: &str) -> List<String> {
    if sep.is_empty() {
        return List::from(vec![s.to_string()]);
    }
    s.split(sep).map(String::from).collect()
}
-/
def strSplitOn (s sep : String) : List String :=
  if h : sep.toList = [] then [s] else hSplit s sep h

theorem strSplitOn_spec (s sep : String) : strSplitOn s sep = String.splitOn s sep := by
  by_cases h : sep.toList = []
  · have : sep = "" := by
      rw [← String.ofList_toList (s := sep), h]
    subst this
    simp [strSplitOn, String.splitOn]
  · have hne : (sep == "") = false := by
      cases e : (sep == "") with
      | false => rfl
      | true =>
        exfalso; apply h
        have : sep = "" := by simpa using e
        subst this; rfl
    simp only [strSplitOn, h, dite_false, String.splitOn, hne]
    have := splitAux s sep h (s.toList.length + 0) s.toList.length [] [] [] sep.toList s.toList []
      (by simp) rfl (by simp) (by simp) h
    simp only [List.append_nil, List.nil_append, sz_nil] at this
    show _ = String.splitOnAux s sep ⟨0⟩ ⟨0⟩ ⟨0⟩ []
    rw [this]
    simp [hSplit]


/-! ### The pieces of a split, and `replace` as their interleaving -/

/-- The pieces' first element absorbs the accumulator. -/
theorem spGo_acc (pat : List Char) (hp : pat ≠ []) : ∀ (n : Nat) (l : List Char), l.length = n →
    ∀ (acc : List Char), ∃ p ps, spGo pat hp [] l = p :: ps ∧ spGo pat hp acc l = (acc.reverse ++ p) :: ps := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro l hl acc
  by_cases h : pat <+: l
  · refine ⟨[], spGo pat hp [] (l.drop pat.length), ?_, ?_⟩
    · rw [spGo_match pat hp [] l h]; rfl
    · rw [spGo_match pat hp acc l h]; simp
  · cases l with
    | nil => exact ⟨[], [], by rw [spGo_nil_noprefix]; rfl, by rw [spGo_nil_noprefix]; simp⟩
    | cons c u =>
      obtain ⟨p, ps, h0, h1⟩ := ih u.length (by simp at hl; omega) u rfl [c]
      obtain ⟨q, qs, h2, h3⟩ := ih u.length (by simp at hl; omega) u rfl (c :: acc)
      rw [h0] at h2
      obtain ⟨rfl, rfl⟩ := List.cons.inj h2
      refine ⟨c :: p, ps, ?_, ?_⟩
      · rw [spGo_step pat hp [] c u h, h1]; simp
      · rw [spGo_step pat hp acc c u h, h3]; simp

theorem spGo_ne_nil (pat : List Char) (hp : pat ≠ []) (l : List Char) : spGo pat hp [] l ≠ [] := by
  obtain ⟨p, ps, h, _⟩ := spGo_acc pat hp _ l rfl []
  rw [h]; simp

/-- `str::replace` with a nonempty pattern: the pieces joined with the replacement. -/
def Rs (pat rep : String) (hp : pat.toList ≠ []) (t : String) : String :=
  String.intercalate rep ((spGo pat.toList hp [] t.toList).map String.ofList)

theorem Rs_cons (pat rep : String) (hp : pat.toList ≠ []) (c : Char) (u : String)
    (h : ¬ pat.toList <+: c :: u.toList) :
    Rs pat rep hp (String.singleton c ++ u) = String.singleton c ++ Rs pat rep hp u := by
  obtain ⟨p, ps, h0, h1⟩ := spGo_acc pat.toList hp _ u.toList rfl [c]
  obtain ⟨p', ps', h2, h3⟩ := spGo_acc pat.toList hp _ u.toList rfl []
  rw [h2] at h0
  obtain ⟨rfl, rfl⟩ := List.cons.inj h0
  unfold Rs
  have e : (String.singleton c ++ u).toList = c :: u.toList := by simp
  rw [e, spGo_step _ hp [] c _ h, h1, h2]
  simp only [List.map_cons, intercalate_J, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, String.ofList_cons, String.append_assoc]

theorem Rs_match (pat rep : String) (hp : pat.toList ≠ []) (u : String) :
    Rs pat rep hp (pat ++ u) = rep ++ Rs pat rep hp u := by
  unfold Rs
  have e : (pat ++ u).toList = pat.toList ++ u.toList := by simp
  rw [e, spGo_match _ hp [] _ (List.prefix_append _ _)]
  have : (pat.toList ++ u.toList).drop pat.toList.length = u.toList := by simp
  rw [this]
  obtain ⟨p, ps, h0, _⟩ := spGo_acc pat.toList hp _ u.toList rfl []
  rw [h0]
  simp only [List.reverse_nil, List.map_cons, intercalate_J, icJ, List.foldr_cons]
  simp [String.append_assoc]

end Correctness.Runtime.RustStrSplit
