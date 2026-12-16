import Leanto.Denote
import Correctness.Target.TS.IRInv
import Correctness.Transcription.MapKeys

/-!
# Link 1: `Std.HashMap` and `Std.HashSet` primitives

`denMap` (Leanto/Denote.lean) gives the IR's map primitives (`empty`,
`insert`, `erase`, `get?`, `getD`, `contains`, `size`, `isEmpty`) the Lean
operations the transcription prints, on a map (`STy.hmap`) or a set
(`STy.hset`, the IR's map to `Unit`). Each is the evaluator's arm
(Leanto/IR/EvalPrim.lean) on encoded arguments: MapKeys.lean shows the
evaluator's key reading changes nothing on them and that each operation
commutes with the encoding. One step is not an identity: the evaluator runs a
set's `insert` as a map's `insert` of `()`, which replaces an equal key, where
Lean's `HashSet.insert` is `insertIfNew`; they agree because every covered
key type's `==` is lawful (`insert_unit`, `lawfulK`).
-/

namespace Correctness.Transcription

open Leanto.IR Leanto.IR.Eval Leanto.Denote Correctness.Eval Correctness.Transcription.MapKeys

section
variable {U : Univ}

/-- An encoded key argument is read without a fault. -/
theorem keyOf_enc (M : TyMap) (k : KTy) (y : (k.toSTy).T M) :
    keyOf (enc M k.toSTy y) = pure (k.toKey (k.ofS M y)) := by
  unfold keyOf
  simp only [toKeyL_enc]
  rfl

/-- An encoded map and key argument are read unchanged. -/
theorem mapKeyOf_enc (M : TyMap) (k : KTy) {β : Type} (ψ : β → Val) (m : @Std.HashMap k.T β k.beqI k.hashI)
    (y : (k.toSTy).T M) :
    mapKeyOf (rmap k ψ m) (enc M k.toSTy y) = pure (rmap k ψ m, k.toKey (k.ofS M y)) := by
  unfold mapKeyOf
  rw [keyOf_enc]
  simp only [pure_bind]
  rw [mapKeyIn_enc]

set_option hygiene false in
/-- Run the arm on the encoded arguments, past `mapOf`. -/
local macro "map_run" : tactic => `(tactic| (
  simp only [Option.some.injEq, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  simp only [encs] at hr
  unfold evalPrimArms at hr
  simp only [enc, encMap, encSet, mapOf, pure_bind] at hr))

/-- **A map or set primitive is the evaluator's.** -/
theorem denMap_sound {op : Prim} {t : STy} {hs : Option (List STy)} {ts : List STy}
    {f : Ts U.M ts → t.T U.M}
    (h : denMap (U := U) op t hs = some ⟨ts, f⟩) (ap : Val → List Val → EvalM Val) (x : Ts U.M ts)
    (p : Program) (s s' : EvalState) (v : Val)
    (hr : runM (evalPrimArms ap op (encs U.M ts x)) p s = .ok (v, s')) : v = enc U.M t (f x) := by
  unfold denMap at h
  split at h
  · -- map_empty, hmap
    map_run
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    simp only [enc, encMap]
    exact congrArg Val.map (empty_enc _ _)
  · -- map_empty, hset
    map_run
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    simp only [enc, encSet_eq]
    exact congrArg Val.map (empty_enc _ _)
  · -- map_insert, hmap
    map_run
    rw [mapKeyOf_enc U.M] at hr
    simp only [pure_bind] at hr
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    simp only [enc, encMap]
    exact congrArg Val.map (insert_enc _ _ _ _ _)
  · -- map_insert, hset
    map_run
    rw [mapKeyOf_enc U.M] at hr
    simp only [pure_bind] at hr
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    simp only [enc, encSet_eq]
    exact congrArg Val.map (set_insert_enc _ _ _)
  · -- map_erase, hmap
    map_run
    rw [mapKeyOf_enc U.M] at hr
    simp only [pure_bind] at hr
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    simp only [enc, encMap]
    exact congrArg Val.map (erase_enc _ _ _ _)
  · -- map_erase, hset
    map_run
    rw [mapKeyOf_enc U.M] at hr
    simp only [pure_bind] at hr
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    simp only [enc, encSet_eq]
    exact congrArg Val.map (erase_enc _ _ _ _)
  · -- map_get_d
    split at h
    · split at h
      · rename_i k v' _ _ hv
        subst hv
        map_run
        rw [mapKeyOf_enc U.M] at hr
        simp only [pure_bind] at hr
        obtain ⟨rfl, -⟩ := runM_pure_ok' hr
        exact getD_enc _ _ _ _ _
      · simp at h
    · simp at h
  · -- map_get
    split at h
    · split at h
      · rename_i k v' _ hv
        subst hv
        map_run
        rw [mapKeyOf_enc U.M] at hr
        simp only [pure_bind] at hr
        obtain ⟨rfl, -⟩ := runM_pure_ok' hr
        simp only [enc]
        rw [get?_enc]
      · simp at h
    · simp at h
  · -- map_contains
    split at h
    · map_run
      rw [mapKeyOf_enc U.M] at hr
      simp only [pure_bind] at hr
      obtain ⟨rfl, -⟩ := runM_pure_ok' hr
      simp only [enc]
      rw [contains_enc]
    · map_run
      rw [mapKeyOf_enc U.M] at hr
      simp only [pure_bind] at hr
      obtain ⟨rfl, -⟩ := runM_pure_ok' hr
      simp only [enc]
      rw [contains_enc]
      rfl
    · simp at h
  · -- map_size
    split at h
    · map_run
      obtain ⟨rfl, -⟩ := runM_pure_ok' hr
      rfl
    · map_run
      obtain ⟨rfl, -⟩ := runM_pure_ok' hr
      rfl
    · simp at h
  · -- map_is_empty
    split at h
    · map_run
      obtain ⟨rfl, -⟩ := runM_pure_ok' hr
      rfl
    · map_run
      obtain ⟨rfl, -⟩ := runM_pure_ok' hr
      rfl
    · simp at h
  · simp at h

end

end Correctness.Transcription
