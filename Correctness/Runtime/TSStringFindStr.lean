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

end Correctness.Runtime.TSString
