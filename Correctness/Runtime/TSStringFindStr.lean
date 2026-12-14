import Correctness.Runtime.TSStringFind

/-!
# `runtime/ts/runtime.ts`: `strFindStr` equals Lean's string search (M4, strings, part 5)

Lean's `Pos.find?` with a `String` pattern (the IR evaluator's `string_find_str`) tests at each
character boundary from `q` (the end included) whether the rest of the string starts with the
pattern. Here that is `fwdGo` with `hit p = (extract s p end).startsWith pat`, which is shown to be
`splitFirst`: the characters consumed before the first suffix that has the pattern as a prefix.
-/

namespace Correctness.Runtime.TSString

open Leanto.IR Leanto.IR.Eval

theorem map_toNat_inj : ∀ (l1 l2 : List UInt8), l1.map UInt8.toNat = l2.map UInt8.toNat → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [UInt8.toNat_inj.1 h.1, map_toNat_inj l1 l2 h.2]

theorem bytesL_inj (xs ys : List Char) (h : bytesL xs = bytesL ys) : xs = ys := by
  unfold bytesL at h
  have h1 := map_toNat_inj _ _ h
  have h2 : (String.ofList xs).toByteArray = (String.ofList ys).toByteArray := by
    have : (String.ofList xs).toByteArray.data = (String.ofList ys).toByteArray.data := Array.toList_inj.1 h1
    cases hx : (String.ofList xs).toByteArray
    cases hy : (String.ofList ys).toByteArray
    rw [hx, hy] at this
    simp at this
    rw [this]
  have h3 := String.toByteArray_inj.1 h2
  have := congrArg String.toList h3
  simpa using this

/-! ## `strFindStr` -/

/-- The characters consumed before the first suffix that starts with `ps` (the end counts). -/
def splitFirst (ps : List Char) : List Char → Option (List Char)
  | [] => if ps = [] then some [] else none
  | c :: cs => if ps.isPrefixOf (c :: cs) = true then some [] else (splitFirst ps cs).map (c :: ·)

theorem extract_boundary (pre cs : List Char) :
    (String.Pos.Raw.extract (String.ofList (pre ++ cs)) ⟨(bytesL pre).length⟩
      (String.ofList (pre ++ cs)).rawEndPos).toList = cs := by
  have hN : (String.ofList (pre ++ cs)).rawEndPos.byteIdx = (bytesL pre).length + (bytesL cs).length := by
    simp [String.byteIdx_rawEndPos, size_ofList, bytesL_append]
  cases cs with
  | nil =>
    unfold String.Pos.Raw.extract
    have : (⟨(bytesL pre).length⟩ : String.Pos.Raw).byteIdx ≥ (String.ofList (pre ++ [])).rawEndPos.byteIdx := by
      show _ ≥ _
      rw [hN, bytesL_nil]; simp
    simp only [this, ↓reduceIte]
    rfl
  | cons c cs =>
    have hpos := Char.utf8Size_pos c
    have hlen : (bytesL (c :: cs)).length = c.utf8Size + (bytesL cs).length := by
      rw [bytesL_cons', List.length_append, encBytes_length]
    have hlt : (bytesL pre).length < (bytesL pre).length + (bytesL (c :: cs)).length := by omega
    have e : (String.ofList (pre ++ c :: cs)).rawEndPos = ⟨(bytesL pre).length + (bytesL (c :: cs)).length⟩ := by
      ext; exact hN
    rw [e]
    have key := go₁_eq (pre ++ c :: cs) 0 (bytesL pre).length ((bytesL pre).length + (bytesL (c :: cs)).length) hlt
    rw [extract_toList _ _ _ hlt]
    generalize String.Pos.Raw.extract.go₁ (pre ++ c :: cs) ⟨0⟩ ⟨0 + (bytesL pre).length⟩
      ⟨0 + ((bytesL pre).length + (bytesL (c :: cs)).length)⟩ = ys at key ⊢
    apply bytesL_inj
    rw [key]
    have hB : bytesL (pre ++ c :: cs) = bytesL pre ++ bytesL (c :: cs) := bytesL_append _ _
    have h0 : charStartB (bytesL (c :: cs)) 0 = true := charStartB_zero _
    unfold exB endB
    rw [hB]
    have hs : charStartB (bytesL pre ++ bytesL (c :: cs)) (bytesL pre).length = true := by
      have := charStartB_append_right (bytesL pre) (bytesL (c :: cs)) 0
      rw [Nat.add_zero] at this
      rw [this]; exact h0
    have hnl : ¬ ((bytesL pre ++ bytesL (c :: cs)).length ≤ (bytesL pre).length) := by
      rw [List.length_append]; omega
    have hend : ¬ ((bytesL pre).length + (bytesL (c :: cs)).length < (bytesL pre ++ bytesL (c :: cs)).length) := by
      rw [List.length_append]; omega
    simp only [hnl, hs, hend, false_or, Bool.false_eq_true, and_false, ↓reduceIte]
    rw [List.drop_append_of_le_length (by omega)]
    simp [List.length_append]

theorem hit_str (ps pre cs : List Char) :
    (String.Pos.Raw.extract (String.ofList (pre ++ cs)) ⟨(bytesL pre).length⟩
      (String.ofList (pre ++ cs)).rawEndPos).startsWith (String.ofList ps) = ps.isPrefixOf cs := by
  have h := extract_boundary pre cs
  rw [Bool.eq_iff_iff, String.startsWith_string_iff, h, String.toList_ofList]
  simp [List.isPrefixOf_iff_prefix]

theorem fwdGo_str (ps : List Char) (cs : List Char) : ∀ pre : List Char,
    fwdGo (String.ofList (pre ++ cs))
      (fun p => (String.Pos.Raw.extract (String.ofList (pre ++ cs)) ⟨p⟩
        (String.ofList (pre ++ cs)).rawEndPos).startsWith (String.ofList ps)) (bytesL pre).length =
    (splitFirst ps cs).map (fun mid => (bytesL pre).length + (bytesL mid).length) := by
  induction cs with
  | nil =>
    intro pre
    have hs : String.utf8ByteSize (String.ofList (pre ++ [])) = (bytesL pre).length := by
      rw [size_ofList, List.append_nil]
    have hnil : ps.isPrefixOf [] = decide (ps = []) := by cases ps <;> simp [List.isPrefixOf]
    rw [fwdGo]
    simp only [hit_str, hnil, splitFirst, hs, ge_iff_le, Nat.le_refl, ↓reduceDIte]
    by_cases h : ps = []
    · simp [h, bytesL_nil]
    · simp [h]
  | cons c cs ih =>
    intro pre
    obtain ⟨hlead, hch, hget⟩ := char_at_boundary pre c cs
    have hpos := Char.utf8Size_pos c
    have hs : String.utf8ByteSize (String.ofList (pre ++ c :: cs)) =
        (bytesL pre).length + c.utf8Size + (bytesL cs).length := by
      rw [size_ofList, bytesL_append, bytesL_cons', List.length_append, List.length_append, encBytes_length]; omega
    rw [fwdGo]
    simp only [hit_str]
    by_cases hc : ps.isPrefixOf (c :: cs) = true
    · simp [hc, splitFirst, bytesL_nil]
    · have hnge : ¬ (bytesL pre).length ≥ String.utf8ByteSize (String.ofList (pre ++ c :: cs)) := by
        rw [hs]; omega
      have hnext : (String.Pos.Raw.next (String.ofList (pre ++ c :: cs)) (posOf (bytesL pre).length)).byteIdx
          = (bytesL pre).length + c.utf8Size := by
        unfold String.Pos.Raw.next
        show (bytesL pre).length + ((String.Pos.Raw.get _ ⟨(bytesL pre).length⟩).utf8Size) = _
        rw [hget]
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hnge, dite_false, hnext, splitFirst]
      have := ih (pre ++ [c])
      rw [bytesL_append, bytesL_cons', bytesL_nil, List.append_nil, List.append_assoc, List.singleton_append,
        List.length_append, encBytes_length] at this
      rw [this]
      cases hsf : splitFirst ps cs <;> simp [hsf, bytesL_cons', encBytes_length]
      omega

/-! ## The UTF-16 search -/

theorem enc_append (xs ys : List Char) : enc (xs ++ ys) = enc xs ++ enc ys := by
  simp [enc, List.flatMap_append]

theorem enc_length_zero (xs : List Char) : (enc xs).length = 0 ↔ xs = [] := by
  cases xs with
  | nil => simp [enc]
  | cons c cs => have := enc_length_pos c cs; constructor <;> intro h <;> simp_all <;> omega

theorem isPrefixOf_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → β) (hf : ∀ a b, f a = f b → a = b) :
    ∀ (ps cs : List α), (ps.map f).isPrefixOf (cs.map f) = true → ps.isPrefixOf cs = true
  | [], _, _ => by simp [List.isPrefixOf]
  | _ :: _, [], h => by simp [List.isPrefixOf] at h
  | p :: ps, c :: cs, h => by
    simp only [List.map_cons, List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨by rw [hf _ _ h.1], isPrefixOf_map_inj f hf ps cs h.2⟩

theorem enc_prefix_inj (ps cs : List Char) (h : (enc ps).isPrefixOf (enc cs) = true) :
    ps.isPrefixOf cs = true := by
  rw [List.isPrefixOf_iff_prefix] at h
  obtain ⟨R, hR⟩ := h
  have h1 := decodeCP_enc cs []
  rw [← hR, List.append_nil, decodeCP_enc ps R] at h1
  simp only [List.append_nil, decodeCP_nil] at h1
  have hp : (ps.map (fun c => c.val.toNat)).isPrefixOf (cs.map (fun c => c.val.toNat)) = true := by
    rw [List.isPrefixOf_iff_prefix, ← h1]; exact ⟨_, rfl⟩
  exact isPrefixOf_map_inj _ (fun a b h => char_eq_of_toNat a b h) ps cs hp

/-- -- model: `StringIndexOf(s, pat, start)` of ECMA-262 (the loop of `String.prototype.indexOf`,
22.1.3.9): the smallest `k ≥ start` with `k + |pat| ≤ |s|` whose units from `k` are `pat`'s, else
`-1`. The loop runs at most `|s| + 1 - start` times, which is the fuel. -/
def jsScanF : Nat → Units → Units → Nat → Option Nat
  | 0, _, _, _ => none
  | f + 1, A, pat, k =>
    if k + pat.length ≤ A.length then
      (if pat.isPrefixOf (A.drop k) = true then some k else jsScanF f A pat (k + 1))
    else none

/-- -- model: `s.indexOf(pat, from)` (ECMA-262 `String.prototype.indexOf`): the start is clamped to
`[0, |s|]`, then `StringIndexOf`. -/
def jsIndexOf (A pat : Units) (from' : Nat) : Option Nat :=
  jsScanF (A.length + 1 - min from' A.length) A pat (min from' A.length)

/-- A unit is a trail surrogate. -/
def isTrail (x : Nat) : Prop := 0xDC00 ≤ x ∧ x ≤ 0xDFFF

theorem encCP_len_two (c : Char) (h : (encCP c.val.toNat).length = 2) :
    ∃ a b, encCP c.val.toNat = [a, b] ∧ isTrail b := by
  have hv := char_valid c
  have h2 := encCP_length c.val.toNat
  have hbig : 0xFFFF < c.val.toNat := by
    refine Classical.byContradiction fun hh => ?_
    simp only [hh, ↓reduceIte] at h2; omega
  unfold encCP
  simp only [show ¬ (c.val.toNat < 0x10000) by omega, ↓reduceIte]
  exact ⟨_, _, rfl, by unfold isTrail; omega⟩

theorem encCP_head_not_trail (c : Char) (u : Nat) (r : Units) (h : encCP c.val.toNat = u :: r) : ¬ isTrail u := by
  have hv := char_valid c
  unfold encCP at h
  by_cases hb : c.val.toNat < 0x10000
  · simp only [hb, ↓reduceIte] at h
    injection h with h1 h2
    unfold isTrail; omega
  · simp only [hb, ↓reduceIte] at h
    injection h with h1 h2
    unfold isTrail; omega


theorem jsScanF_over (g : Nat) (A pat : Units) (j : Nat) (h : A.length < j + pat.length) :
    jsScanF g A pat j = none := by
  cases g with
  | zero => rfl
  | succ g => simp only [jsScanF]; rw [if_neg (by omega)]

theorem jsScanF_nonmatch (g : Nat) (A pat : Units) (j : Nat) (hn : ¬ pat.isPrefixOf (A.drop j) = true) :
    jsScanF (g + 1) A pat j = jsScanF g A pat (j + 1) := by
  simp only [jsScanF, hn]
  by_cases h : j + pat.length ≤ A.length
  · simp [h]
  · rw [jsScanF_over g A pat (j + 1) (by omega)]; simp [h]

theorem enc_prefix (ps cs : List Char) (h : ps.isPrefixOf cs = true) : (enc ps).isPrefixOf (enc cs) = true := by
  rw [List.isPrefixOf_iff_prefix] at h ⊢
  obtain ⟨r, rfl⟩ := h
  exact ⟨enc r, by rw [enc_append]⟩


theorem encCP_cons (c : Char) : ∃ u r, encCP c.val.toNat = u :: r := by
  unfold encCP; split
  · exact ⟨_, [], rfl⟩
  · exact ⟨_, _, rfl⟩

theorem enc_cons_head (c : Char) (cs : List Char) : ∃ u r, enc (c :: cs) = u :: (r ++ enc cs) ∧
    encCP c.val.toNat = u :: r := by
  obtain ⟨u, r, h⟩ := encCP_cons c
  exact ⟨u, r, by rw [enc_cons, h]; rfl, h⟩

theorem scan_eq (ps : List Char) (cs : List Char) : ∀ (pre : List Char) (f : Nat),
    f = (enc (pre ++ cs)).length + 1 - (enc pre).length →
    jsScanF f (enc (pre ++ cs)) (enc ps) (enc pre).length =
      (splitFirst ps cs).map (fun mid => (enc pre).length + (enc mid).length) := by
  induction cs with
  | nil =>
    intro pre f hf
    rw [List.append_nil] at hf ⊢
    have hf1 : f = 1 := by omega
    subst hf1
    simp only [jsScanF, splitFirst]
    by_cases h : ps = []
    · subst h; simp [enc, List.isPrefixOf]
    · have : 0 < (enc ps).length := by
        cases ps with
        | nil => exact absurd rfl h
        | cons c cs => exact enc_length_pos c cs
      have h2 : ¬ ((enc pre).length + (enc ps).length ≤ (enc pre).length) := by omega
      simp [h2, h]
  | cons c cs ih =>
    intro pre f hf
    have hAe : enc (pre ++ c :: cs) = enc pre ++ enc (c :: cs) := enc_append _ _
    have hdrop : (enc (pre ++ c :: cs)).drop (enc pre).length = enc (c :: cs) := by
      rw [hAe, List.drop_left']; rfl
    have hlen : (enc (pre ++ c :: cs)).length = (enc pre).length + (enc (c :: cs)).length := by
      rw [hAe, List.length_append]
    obtain ⟨u, r, hcs, hcp⟩ := enc_cons_head c cs
    have hcl : 0 < (enc (c :: cs)).length := by rw [hcs]; simp
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hp : ps.isPrefixOf (c :: cs) = true
    · have hp' := enc_prefix _ _ hp
      have hle := (List.isPrefixOf_iff_prefix.1 hp').length_le
      have hc : (enc pre).length + (enc ps).length ≤ (enc (pre ++ c :: cs)).length := by omega
      simp only [jsScanF, hc, ↓reduceIte, hdrop, hp', splitFirst, hp, Option.map_some]
      simp
      rfl
    · have hp' : ¬ (enc ps).isPrefixOf (enc (c :: cs)) = true := fun h => hp (enc_prefix_inj _ _ h)
      have hnpre : ¬ (enc ps).isPrefixOf ((enc (pre ++ c :: cs)).drop (enc pre).length) = true := by
        rw [hdrop]; exact hp'
      rw [jsScanF_nonmatch _ _ _ _ hnpre]
      have hps : ps ≠ [] := by rintro rfl; exact hp (by simp [List.isPrefixOf])
      have hrhs : splitFirst ps (c :: cs) = (splitFirst ps cs).map (c :: ·) := by
        simp [splitFirst, hp]
      have hencc : (enc [c]) = encCP c.val.toNat := by simp [enc]
      have hk : ∀ n, (enc (pre ++ [c])).length = (enc pre).length + n ↔ (encCP c.val.toNat).length = n := by
        intro n; rw [enc_append, List.length_append, hencc]; omega
      have hassoc : pre ++ [c] ++ cs = pre ++ c :: cs := by simp
      have hmap : ∀ n, (encCP c.val.toNat).length = n →
          (splitFirst ps cs).map (fun mid => (enc pre).length + (enc (c :: mid)).length) =
          (splitFirst ps cs).map (fun mid => (enc (pre ++ [c])).length + (enc mid).length) := by
        intro n hn
        have hk' := (hk n).2 hn
        congr 1; funext mid
        rw [enc_cons, List.length_append, hk', hn]; omega
      have hlen2 := encCP_length c.val.toNat
      by_cases hone : (encCP c.val.toNat).length = 1
      · have hk1 := (hk 1).2 hone
        have := ih (pre ++ [c]) f' (by rw [hassoc, hk1, hlen]; omega)
        rw [hassoc, hk1] at this
        rw [hrhs, Option.map_map]
        have e := hmap 1 hone
        rw [show (fun mid => (enc pre).length + (enc mid).length) ∘ (c :: ·) =
          (fun mid => (enc pre).length + (enc (c :: mid)).length) from rfl, e, ← hk1]
        rw [← hk1] at this
        exact this
      · have htwo : (encCP c.val.toNat).length = 2 := by
          have : (encCP c.val.toNat).length = 1 ∨ (encCP c.val.toNat).length = 2 := by
            split at hlen2 <;> omega
          omega
        obtain ⟨a, b, hab, hb⟩ := encCP_len_two c htwo
        have hk2 := (hk 2).2 htwo
        -- the unit at k + 1 is the trail surrogate `b`
        have hdrop1 : (enc (pre ++ c :: cs)).drop ((enc pre).length + 1) = b :: enc cs := by
          rw [hAe, List.drop_append, List.drop_of_length_le (by omega)]
          rw [enc_cons, hab, List.nil_append]
          simp only [Nat.add_sub_cancel_left]
          rfl
        obtain ⟨c', ps', rfl⟩ : ∃ c' ps', ps = c' :: ps' := by
          cases ps with
          | nil => exact absurd rfl hps
          | cons c' ps' => exact ⟨c', ps', rfl⟩
        obtain ⟨u0, r0, hu0⟩ := encCP_cons c'
        have hnt := encCP_head_not_trail c' u0 r0 hu0
        have hnp1 : ¬ (enc (c' :: ps')).isPrefixOf ((enc (pre ++ c :: cs)).drop ((enc pre).length + 1)) = true := by
          rw [hdrop1, enc_cons, hu0]
          simp only [List.cons_append, List.isPrefixOf, Bool.and_eq_true, beq_iff_eq, not_and]
          intro h; exact absurd (h ▸ hb) hnt
        have hel : (enc (c :: cs)).length = 2 + (enc cs).length := by
          rw [enc_cons, hab, List.length_append]; rfl
        obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
        rw [jsScanF_nonmatch _ _ _ _ hnp1]
        have := ih (pre ++ [c]) f'' (by rw [hassoc, hk2, hlen]; omega)
        rw [hassoc, hk2] at this
        rw [hrhs, Option.map_map]
        have e := hmap 2 htwo
        rw [show (fun mid => (enc pre).length + (enc mid).length) ∘ (c :: ·) =
          (fun mid => (enc pre).length + (enc (c :: mid)).length) from rfl, e]
        rw [show (enc pre).length + 1 + 1 = (enc pre).length + 2 by omega, hk2]
        exact this

end Correctness.Runtime.TSString
