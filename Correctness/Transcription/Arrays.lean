import Leanto.Denote
import Correctness.Target.TS.IRInv

/-!
# Link 1: arrays and a loop's cursor

`denArr` (Leanto/Denote.lean) gives the IR's array primitives (`push`,
`set!`, `getD`, `size`, `empty`, `toList`) and a lowered loop's cursor
(`index_zero`, `index_add`, `index_lt`, `list_done`, `list_at`) the Lean
operations the transcription prints. Each is the evaluator's arm
(Leanto/IR/EvalPrim.lean) on encoded arguments: an array is encoded element
by element (`enc (.array t) xs = .array (xs.map (enc t))`).
-/

namespace Correctness.Transcription

open Leanto.IR Leanto.IR.Eval Leanto.Denote Correctness.Eval

section
variable {U : Univ}

set_option hygiene false in
/-- Run the arm on the encoded arguments, down to its `pure` (or its fault). -/
local macro "arr_run" : tactic => `(tactic| (
  simp only [Option.some.injEq, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  simp only [encs] at hr
  unfold evalPrimArms at hr
  simp only [enc, arrayOf, listOf, natOf, pure_bind] at hr))

set_option hygiene false in
/-- The arm's value is the encoding of the Lean operation's. -/
local macro "arr_val" : tactic => `(tactic| (
  obtain ⟨rfl, -⟩ := runM_pure_ok' hr
  simp [enc]))

theorem getElem!_enc {α : Type} [Inhabited α] (e : α → Val) (xs : List α) (i : Nat) (v : Val)
    (h : (xs.map e)[i]? = some v) : v = e xs[i]! := by
  rw [List.getElem?_map] at h
  cases hx : xs[i]? with
  | none => rw [hx] at h; cases h
  | some a =>
    rw [hx] at h
    cases h
    have hi : i < xs.length := (List.getElem?_eq_some_iff.mp hx).1
    rw [getElem!_pos xs i hi]
    rw [List.getElem?_eq_getElem hi] at hx
    cases hx
    rfl

theorem getElem!_enc_arr {α : Type} [Inhabited α] (e : α → Val) (xs : Array α) (i : Nat) (v : Val)
    (h : (xs.map e).toList[i]? = some v) : v = e xs[i]! := by
  rw [Array.toList_map, List.getElem?_map] at h
  cases hx : xs.toList[i]? with
  | none => rw [hx] at h; cases h
  | some a =>
    rw [hx] at h
    cases h
    have hi : i < xs.toList.length := (List.getElem?_eq_some_iff.mp hx).1
    have hi' : i < xs.size := by simpa using hi
    rw [getElem!_pos xs i hi']
    rw [List.getElem?_eq_getElem hi] at hx
    cases hx
    simp

theorem getElem!_enc_arr' {α : Type} [Inhabited α] (e : α → Val) (xs : Array α) (i : Nat) (v : Val)
    (h : (xs.map e)[i]? = some v) : v = e xs[i]! := by
  rw [Array.getElem?_map] at h
  cases hx : xs[i]? with
  | none => rw [hx] at h; cases h
  | some a =>
    rw [hx] at h
    cases h
    have hi : i < xs.size := (Array.getElem?_eq_some_iff.mp hx).1
    rw [getElem!_pos xs i hi]
    rw [Array.getElem?_eq_getElem hi] at hx
    cases hx
    rfl

/-- **An array or cursor primitive is the evaluator's.** -/
theorem denArr_sound {op : Prim} {t : STy} {hs : Option (List STy)} {ts : List STy}
    {f : Ts U.M ts → t.T U.M}
    (h : denArr (U := U) op t hs = some ⟨ts, f⟩) (ap : Val → List Val → EvalM Val) (x : Ts U.M ts)
    (p : Program) (s s' : EvalState) (v : Val)
    (hr : runM (evalPrimArms ap op (encs U.M ts x)) p s = .ok (v, s')) : v = enc U.M t (f x) := by
  unfold denArr at h
  split at h
  · -- array_push
    arr_run; arr_val
  · -- array_set
    arr_run
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    simp only [enc, Array.size_map]
    by_cases hi : x.2.1 < x.1.size
    · simp [hi, Array.set!_eq_setIfInBounds, Array.setIfInBounds, Array.map_set]
    · simp [hi, Array.set!_eq_setIfInBounds, Array.setIfInBounds]
  · -- array_empty
    arr_run
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    simp only [enc]
    exact congrArg Val.array Array.map_empty.symm
  · -- array_get_d
    arr_run
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    simp only [Array.getD, Array.getElem?_map]
    by_cases hi : x.2.1 < x.1.size
    · simp [hi]
    · simp [hi]
  · -- array_to_list
    arr_run; arr_val
  · -- array_extract
    arr_run
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    simp only [enc]
    rw [Array.map_extract]
  · -- index_zero
    arr_run; arr_val
  · -- index_add
    arr_run; arr_val
  · -- index_lt
    arr_run; arr_val
  · -- array_size
    split at h
    · arr_run; arr_val
    · simp at h
  · -- list_done
    split at h
    · arr_run; arr_val
    · arr_run; arr_val
    · simp at h
  · -- array_get
    split at h
    · rename_i inst _ _
      split at h
      · rename_i hu
        subst hu
        arr_run
        split at hr
        · rename_i w hw
          obtain ⟨rfl, -⟩ := runM_pure_ok' hr
          exact getElem!_enc_arr' _ x.1 _ _ hw
        · exact (runM_failWith_ne hr).elim
      · simp at h
    · simp at h
  · -- list_at
    split at h
    · rename_i inst _ _
      split at h
      · rename_i hu
        subst hu
        arr_run
        split at hr
        · rename_i w hw
          obtain ⟨rfl, -⟩ := runM_pure_ok' hr
          exact getElem!_enc_arr _ x.1 _ _ hw
        · exact (runM_failWith_ne hr).elim
      · simp at h
    · rename_i inst _ _
      split at h
      · rename_i hu
        subst hu
        arr_run
        split at hr
        · rename_i w hw
          obtain ⟨rfl, -⟩ := runM_pure_ok' hr
          exact getElem!_enc _ x.1 _ _ hw
        · exact (runM_failWith_ne hr).elim
      · simp at h
    · simp at h
  · simp at h

end

end Correctness.Transcription
