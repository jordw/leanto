import Leanto.Runtime.TSStringFind
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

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

/-! ## `strFindStr` -/

/-- -- model: `for (let k = lo; k < lo + n; k++) acc += g(k)`: the sum of `g` over the indices
`lo, …, lo + n - 1` (ECMA-262, the `for` statement with `k++`). -/
def sumFrom (g : Nat → Nat) (lo n : Nat) : Nat := ((List.range' lo n).map g).sum

theorem sumFrom_getD (L : List Nat) (g : Nat → Nat) : ∀ (n lo : Nat), lo + n ≤ L.length →
    sumFrom (fun k => g (L.getD k 0)) lo n = (((L.drop lo).take n).map g).sum := by
  intro n
  induction n with
  | zero => intro lo _; simp [sumFrom]
  | succ n ih =>
    intro lo h
    have hlo : lo < L.length := by omega
    have e : (L.drop lo).take (n + 1) = L[lo] :: (L.drop (lo + 1)).take n := by
      rw [List.drop_eq_getElem_cons hlo, List.take_succ_cons]
    rw [e, List.map_cons, List.sum_cons]
    have := ih (lo + 1) (by omega)
    unfold sumFrom at this ⊢
    rw [List.range'_succ, List.map_cons, List.sum_cons, this]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlo]; rfl

/-- The unit's contribution to the UTF-8 size: `c < 0x80 ? 1 : c < 0x800 ? 2 :
c >= 0xD800 && c < 0xDC00 ? 4 : c >= 0xDC00 && c < 0xE000 ? 0 : 3`. -/
def unitBytes (c : Nat) : Nat :=
  if c < 0x80 then 1 else if c < 0x800 then 2
  else if 0xD800 ≤ c ∧ c < 0xDC00 then 4 else if 0xDC00 ≤ c ∧ c < 0xE000 then 0 else 3

theorem unitBytes_bmp (n : Nat) (hv : n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000)) (hb : n < 0x10000) :
    ((encCP n).map unitBytes).sum = if n < 0x80 then 1 else if n < 0x800 then 2 else 3 := by
  unfold encCP
  simp only [hb, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  unfold unitBytes
  by_cases h1 : n < 0x80
  · simp only [h1, ↓reduceIte]; rfl
  · by_cases h2 : n < 0x800
    · simp only [h1, h2, ↓reduceIte]; rfl
    · have h3 : ¬ (0xD800 ≤ n ∧ n < 0xDC00) := by omega
      have h4 : ¬ (0xDC00 ≤ n ∧ n < 0xE000) := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]
      rfl

theorem unitBytes_astral (n : Nat) (hv : n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000)) (hb : ¬ n < 0x10000) :
    ((encCP n).map unitBytes).sum = 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 0x10000 := ⟨n - 0x10000, by omega⟩
  have hm : m < 0x100000 := by omega
  unfold encCP
  simp only [hb, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_sub_cancel]
  unfold unitBytes
  have hq : m / 0x400 < 0x400 := Nat.div_lt_of_lt_mul (by omega)
  have hr : m % 0x400 < 0x400 := Nat.mod_lt _ (by omega)
  generalize m / 0x400 = q at hq ⊢
  generalize m % 0x400 = r at hr ⊢
  have a1 : ¬ (0xD800 + q < 0x80) := by omega
  have a2 : ¬ (0xD800 + q < 0x800) := by omega
  have a3 : (0xD800 ≤ 0xD800 + q ∧ 0xD800 + q < 0xDC00) := by omega
  have b1 : ¬ (0xDC00 + r < 0x80) := by omega
  have b2 : ¬ (0xDC00 + r < 0x800) := by omega
  have b3 : ¬ (0xD800 ≤ 0xDC00 + r ∧ 0xDC00 + r < 0xDC00) := by omega
  have b4 : (0xDC00 ≤ 0xDC00 + r ∧ 0xDC00 + r < 0xE000) := by omega
  simp only [a1, a2, a3, b1, b2, b3, b4, and_self, ↓reduceIte]
  rfl

theorem unitBytes_encCP (c : Char) : ((encCP c.val.toNat).map unitBytes).sum = c.utf8Size := by
  rw [utf8Size_nat]
  by_cases hb : c.val.toNat < 0x10000
  · rw [unitBytes_bmp _ (char_valid c) hb]
    by_cases h1 : c.val.toNat < 0x80
    · simp only [h1, ↓reduceIte, hb]
    · by_cases h2 : c.val.toNat < 0x800
      · simp only [h1, h2, ↓reduceIte, hb]
      · simp only [h1, h2, ↓reduceIte, hb]
  · rw [unitBytes_astral _ (char_valid c) hb]
    have c1 : ¬ c.val.toNat < 0x80 := by omega
    have c2 : ¬ c.val.toNat < 0x800 := by omega
    simp only [c1, c2, hb, ↓reduceIte]

theorem unitBytes_sum (mid : List Char) : ((enc mid).map unitBytes).sum = (bytesL mid).length := by
  induction mid with
  | nil => simp [enc, bytesL_nil]
  | cons c cs ih =>
    rw [enc_cons, List.map_append, List.sum_append, unitBytes_encCP, ih, bytesL_cons', List.length_append,
      encBytes_length]

/-- The `i16 += x >= 0xF0 ? 2 : 1` step, `0` on a continuation byte. -/
def unitsOfByte (x : Nat) : Nat := if cont x then 0 else if 0xF0 ≤ x then 2 else 1

theorem unitsOfByte_enc (c : Char) : ((encBytes c).map unitsOfByte).sum = (encCP c.val.toNat).length := by
  obtain ⟨l, t, hE, hl, -, ht, hlen, hw⟩ := encShape c
  have h0 : (t.map unitsOfByte).sum = 0 := by
    have : t.map unitsOfByte = t.map (fun _ => 0) := by
      apply List.map_congr_left
      intro x hx
      unfold unitsOfByte
      simp [(ht x hx).1]
    rw [this]
    have hz : ∀ t : List Nat, (t.map (fun _ : Nat => 0)).sum = 0 := by
      intro t; induction t with
      | nil => rfl
      | cons a t ih => simp [ih]
    exact hz t
  rw [hE, List.map_cons, List.sum_cons, h0, Nat.add_zero]
  have hsz := utf8Size_nat c
  have hlen2 := encCP_length c.val.toNat
  have hv := char_valid c
  rw [hsz] at hw
  unfold width at hw
  have e : unitsOfByte l = if 0xF0 ≤ l then 2 else 1 := by
    unfold unitsOfByte; simp [hl]
  rw [e, hlen2]
  split <;> split <;> (repeat' split at hw) <;> omega

theorem unitsOfByte_sum (pre : List Char) : ((bytesL pre).map unitsOfByte).sum = (enc pre).length := by
  induction pre with
  | nil => simp [enc, bytesL_nil]
  | cons c cs ih =>
    rw [bytesL_cons', List.map_append, List.sum_append, unitsOfByte_enc, ih, enc_cons, List.length_append]

theorem splitFirst_app (ps : List Char) : ∀ (cs mid : List Char), splitFirst ps cs = some mid →
    ∃ rest, cs = mid ++ rest
  | [], mid, h => by
    simp only [splitFirst] at h
    split at h
    · simp at h; exact ⟨[], by simp [h]⟩
    · simp at h
  | c :: cs, mid, h => by
    simp only [splitFirst] at h
    split at h
    · simp at h; exact ⟨c :: cs, by simp [← h]⟩
    · cases hs : splitFirst ps cs with
      | none => simp [hs] at h
      | some m =>
        simp [hs] at h
        obtain ⟨rest, hr⟩ := splitFirst_app ps cs m hs
        exact ⟨rest, by rw [← h, hr]; rfl⟩

/- source: runtime/ts/runtime.ts
export function strFindStr(s: string, pat: string, q: bigint): bigint | null {
  const u = utf8Of(s);
  const from = Number(q);
  if (u === null) {
    const i = s.indexOf(pat, from);
    return i < 0 ? null : BigInt(i);
  }
  // UTF-16 index of byte `from` (a character start): a 4-byte character is
  // two UTF-16 units, any other one
  let i16 = 0;
  for (let b = 0; b < from; b++) {
    const x = u[b]!;
    if ((x & 0xC0) !== 0x80) i16 += x >= 0xF0 ? 2 : 1;
  }
  const j16 = s.indexOf(pat, i16);
  if (j16 < 0) return null;
  // back to bytes: the UTF-8 size of the units from i16 to j16
  let at = from;
  for (let k = i16; k < j16; k++) {
    const c = s.charCodeAt(k);
    at += c < 0x80 ? 1 : c < 0x800 ? 2 : c >= 0xD800 && c < 0xDC00 ? 4 : c >= 0xDC00 && c < 0xE000 ? 0 : 3;
  }
  return BigInt(at);
}
-/
def strFindStr (A pat : Units) (q : Nat) : Option Nat :=
  match utf8Of A with
  | none => jsIndexOf A pat q
  | some B =>
    let i16 := sumFrom (fun b => unitsOfByte (byteAt B b)) 0 q
    match jsIndexOf A pat i16 with
    | none => none
    | some j16 => some (q + sumFrom (fun k => unitBytes (A.getD k 0)) i16 (j16 - i16))

theorem strFindStr_eq (ps pre cs : List Char) :
    strFindStr (enc (pre ++ cs)) (enc ps) (bytesL pre).length =
      (splitFirst ps cs).map (fun mid => (bytesL pre).length + (bytesL mid).length) := by
  have hlenA : (enc (pre ++ cs)).length = (enc pre).length + (enc cs).length := by rw [enc_append, List.length_append]
  have hscan := scan_eq ps cs pre ((enc (pre ++ cs)).length + 1 - (enc pre).length) rfl
  unfold strFindStr
  rcases utf8Of_cases (pre ++ cs) with ⟨hu, hA, hlt⟩ | hu <;> simp only [hu]
  · -- an ASCII string: units are bytes
    have hpre : enc pre = bytesL pre := by
      apply ascii_bytes'
      intro b hb
      exact hlt b (by rw [bytesL_append]; exact List.mem_append_left _ hb)
    unfold jsIndexOf
    rw [hpre] at hlenA hscan
    have hmin : min (bytesL pre).length (enc (pre ++ cs)).length = (bytesL pre).length := by
      have : (bytesL pre).length ≤ (enc (pre ++ cs)).length := by rw [hlenA]; omega
      omega
    rw [hmin, hscan]
    cases hs : splitFirst ps cs with
    | none => rfl
    | some mid =>
      obtain ⟨rest, hrest⟩ := splitFirst_app ps cs mid hs
      have hm : enc mid = bytesL mid := by
        apply ascii_bytes'
        intro b hb
        exact hlt b (by rw [hrest, bytesL_append, bytesL_append]; simp [hb])
      simp [hm]
  · -- a non-ASCII string
    have hq : sumFrom (fun b => unitsOfByte (byteAt (bytesL (pre ++ cs)) b)) 0 (bytesL pre).length =
        (enc pre).length := by
      have := sumFrom_getD (bytesL (pre ++ cs)) unitsOfByte (bytesL pre).length 0 (by
        rw [bytesL_append, List.length_append]; omega)
      unfold byteAt
      rw [this, List.drop_zero, bytesL_append, List.take_left' rfl, unitsOfByte_sum]
    simp only [hq]
    unfold jsIndexOf
    have hmin : min (enc pre).length (enc (pre ++ cs)).length = (enc pre).length := by
      have : (enc pre).length ≤ (enc (pre ++ cs)).length := by rw [hlenA]; omega
      omega
    rw [hmin, hscan]
    cases hs : splitFirst ps cs with
    | none => rfl
    | some mid =>
      obtain ⟨rest, hrest⟩ := splitFirst_app ps cs mid hs
      simp only [Option.map_some]
      congr 1
      have hd : sumFrom (fun k => unitBytes ((enc (pre ++ cs)).getD k 0)) (enc pre).length
          ((enc pre).length + (enc mid).length - (enc pre).length) = (bytesL mid).length := by
        rw [Nat.add_sub_cancel_left]
        rw [sumFrom_getD (enc (pre ++ cs)) unitBytes _ _ (by rw [hrest, enc_append, enc_append]; simp [List.length_append])]
        have : ((enc (pre ++ cs)).drop (enc pre).length).take (enc mid).length = enc mid := by
          rw [hrest, enc_append pre (mid ++ rest), enc_append mid rest, List.drop_left' rfl, List.take_left' rfl]
        rw [this, unitBytes_sum]
      rw [hd]

/-- `strFindStr` is Lean's forward search with a `String` pattern (`Pos.find?`, the IR evaluator's
`string_find_str`): the first character boundary at or after `q` (the end included) where the rest
of the string starts with the pattern. `q` must be a character boundary. -/
theorem strFindStr_correct (xs ps : List Char) (q : Nat)
    (hq : String.Pos.Raw.isValid (String.ofList xs) ⟨q⟩ = true) :
    searchFwd (String.ofList xs) q
        (fun p => (pure ((String.Pos.Raw.extract (String.ofList xs) ⟨p⟩
          (String.ofList xs).rawEndPos).startsWith (String.ofList ps)) : EvalM Bool)) =
      (pure (strFindStr (enc xs) (enc ps) q) : EvalM (Option Nat)) := by
  obtain ⟨pre, cs, rfl, rfl⟩ := valid_decomp' xs q hq
  have hq' : String.Pos.Raw.isValid (String.ofList (pre ++ cs)) (posOf (bytesL pre).length) = true := hq
  unfold searchFwd
  simp only [hq', ↓reduceIte]
  rw [searchFwdGo_pure _ _ (String.utf8ByteSize (String.ofList (pre ++ cs))) _ (Nat.sub_le _ _)]
  rw [fwdGo_str ps cs pre, strFindStr_eq]

/-! ## `strContains` -/

theorem splitFirst_isSome (ps : List Char) : ∀ cs : List Char, (splitFirst ps cs).isSome = true ↔ ps <:+: cs
  | [] => by
    simp only [splitFirst]
    by_cases h : ps = []
    · simp [h]
    · simp only [h, ↓reduceIte]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro ⟨s, t, hst⟩
      simp at hst
      exact h hst.2.1
  | c :: cs => by
    simp only [splitFirst]
    by_cases h : ps.isPrefixOf (c :: cs) = true
    · simp only [h, ↓reduceIte, Option.isSome_some, true_iff]
      exact (List.isPrefixOf_iff_prefix.1 h).isInfix
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.isSome_map]
      rw [splitFirst_isSome ps cs, List.infix_cons_iff]
      have : ¬ ps <+: c :: cs := fun hp => h (List.isPrefixOf_iff_prefix.2 hp)
      simp [this]

/- source: runtime/ts/runtime.ts
export function strContains(s: string, p: string): boolean {
  return s.includes(p);
}
-/
/-- -- model: `s.includes(p)` (ECMA-262 `String.prototype.includes`): `StringIndexOf(s, p, 0)`
is not `-1`, the same search as `indexOf` from `0`. -/
def strContains (A p : Units) : Bool := (jsIndexOf A p 0).isSome

/-- `strContains` is `String.contains` with a `String` pattern. -/
theorem strContains_correct (xs ps : List Char) :
    strContains (enc xs) (enc ps) = (String.ofList xs).contains (String.ofList ps) := by
  have hscan := scan_eq ps xs [] ((enc ([] ++ xs)).length + 1 - (enc []).length) rfl
  unfold strContains jsIndexOf
  simp only [Nat.zero_min, Nat.sub_zero]
  have hs : jsScanF ((enc xs).length + 1) (enc xs) (enc ps) 0 =
      (splitFirst ps xs).map (fun mid => 0 + (enc mid).length) := by
    simpa [enc] using hscan
  rw [hs, Option.isSome_map, Bool.eq_iff_iff, splitFirst_isSome, String.contains_string_iff]
  simp

end Correctness.Runtime.TSString
