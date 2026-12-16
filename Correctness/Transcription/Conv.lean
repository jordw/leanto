import Correctness.Transcription.Fixed

/-!
# Link 1: conversions between signed widths, and a `String`'s characters

`denConv` (Leanto/Denote.lean) gives `sint<a>_to_sint<b>` the Lean conversion
the transcription prints (`Int64.toInt8`, `Int8.toInt64`, …), and
`string_to_list`, `string_of_list` `String.toList` and `String.ofList`, and
`float_to_int8..64`, `float_to_uint8..64` `Float.toInt8` … `Float.toUInt64`, and
`char_val` `Char.val`, and the same-width conversions between signed and
unsigned (`UInt8.toInt8`, `Int8.toUInt8`, …). Each is
the evaluator's arm (Leanto/IR/EvalPrim.lean) on encoded arguments: a signed
conversion is the value wrapped to the target width (`sintTo`), which is what
Lean's sign extension of the bits computes.
-/

namespace Correctness.Transcription

open Leanto.IR Leanto.IR.Eval Leanto.Denote Correctness.Eval

/-- A width the IR writes `sint b` is `b` bits wide. -/
theorem ofS_some {b : Nat} {a : FW} (h : FW.ofS b = some a) :
    (b = 8 ∧ a = .i8) ∨ (b = 16 ∧ a = .i16) ∨ (b = 32 ∧ a = .i32) ∨ (b = 64 ∧ a = .i64) := by
  unfold FW.ofS at h
  split at h <;> simp_all

theorem charOf_mapM (cs : List Char) :
    List.mapM charOf (cs.map Val.char) = (pure cs : EvalM (List Char)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.mapM_cons, ih]; rfl

section
variable {U : Univ}

set_option maxHeartbeats 1000000 in
/-- **A primitive of `denConv` is the evaluator's.** -/
theorem denConv_sound {op : Prim} {t : STy} {ts : List STy} {f : Ts U.M ts → t.T U.M}
    (h : denConv (U := U) op t = some ⟨ts, f⟩) (ap : Val → List Val → EvalM Val) (x : Ts U.M ts)
    (p : Program) (s s' : EvalState) (v : Val)
    (hr : runM (evalPrimArms ap op (encs U.M ts x)) p s = .ok (v, s')) : v = enc U.M t (f x) := by
  unfold denConv at h
  split at h
  -- the same bits at the other signedness
  iterate 4
    · simp only [Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases h
      simp only [encs, enc, FW.val] at hr
      rw [uintArms_eq _ _ _ _ (Or.inl (by simp))] at hr
      simp only [evalPrimArms.uintPrim, evalPrimArms.sintBitcast, wrapSigned, sops, mkSOps, uops,
        uintOf, bind_pure_comp, Option.map_some, bne_self_eq_false, Bool.false_eq_true, ite_false] at hr
      obtain ⟨rfl, -⟩ := runM_pure_ok' hr
      simp only [enc, FW.val]
      congr 2
      first
        | (apply Int8.toBitVec_inj.mp; simp [Int8.toBitVec_ofInt, UInt8.toBitVec_toInt8])
        | (apply Int16.toBitVec_inj.mp; simp [Int16.toBitVec_ofInt, UInt16.toBitVec_toInt16])
        | (apply Int32.toBitVec_inj.mp; simp [Int32.toBitVec_ofInt, UInt32.toBitVec_toInt32])
        | (apply Int64.toBitVec_inj.mp; simp [Int64.toBitVec_ofInt, UInt64.toBitVec_toInt64])
  iterate 4
    · simp only [Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases h
      simp only [encs, enc, FW.val] at hr
      rw [sintArms_eq _ _ _ _ (Or.inl (by simp))] at hr
      simp only [evalPrimArms.sintPrim, sops, mkSOps, sintOf] at hr
      simp [uintOfNat] at hr
      obtain ⟨rfl, -⟩ := runM_pure_ok' hr
      simp [enc, FW.val]
  · rename_i b o k _ _ _ _
    split at h
    · rename_i a ha
      split at h
      · rename_i ho
        subst ho
        cases hg : FW.sconv a k with
        | none => rw [hg] at h; simp at h
        | some g =>
          rw [hg] at h
          simp only [Option.map_some, Option.some.injEq, Sigma.mk.injEq] at h
          obtain ⟨rfl, h⟩ := h
          cases h
          rcases ofS_some ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          cases k <;> simp only [FW.sconv, reduceCtorEq, Option.some.injEq] at hg <;> subst hg <;>
          · simp only [encs, enc, FW.val] at hr
            rw [sintArms_eq _ _ _ _ (Or.inl (by simp))] at hr
            simp only [FW.toSName, evalPrimArms.sintPrim, evalPrimArms.sintTo, wrapSigned, sops, mkSOps,
              sintOf, bind_pure_comp, Option.map_some] at hr
            obtain ⟨rfl, -⟩ := runM_pure_ok' hr
            simp [enc, FW.val]
      · simp at h
    · simp at h
  · simp only [Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases h
    simp only [encs] at hr
    unfold evalPrimArms at hr
    simp only [enc, strOf, pure_bind] at hr
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    rfl
  · simp only [Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases h
    simp only [encs] at hr
    unfold evalPrimArms at hr
    simp only [enc, listOf, charOf_mapM, pure_bind] at hr
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    rfl
  all_goals first
    | (simp only [Option.some.injEq, Sigma.mk.injEq] at h
       obtain ⟨rfl, h⟩ := h
       cases h
       simp only [encs] at hr
       unfold evalPrimArms at hr
       simp only [enc, floatOf, charOf, pure_bind] at hr
       obtain ⟨rfl, -⟩ := runM_pure_ok' hr
       rfl)
    | simp at h

end

end Correctness.Transcription
