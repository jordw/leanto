import Leanto.Denote
import Correctness.Target.TS.IRInv

/-!
# Link 1: the fixed-width integers

`denFixed` (Leanto/Denote.lean) gives the IR's `uint<bits>_<op>` and
`sint<bits>_<op>` primitives the Lean operations of `UInt8` … `Int64`, as the
transcription prints them. Each is the evaluator's: the evaluator runs the
same Lean operation (`uops`, `sops`, Leanto/IR/EvalPrim.lean) on the values
read back from their IR form (`ofNat (toNat x) = x`, `ofInt (toInt x) = x`).
-/

namespace Correctness.Transcription

open Leanto.IR Leanto.IR.Eval Leanto.Denote Correctness.Eval

/-- The IR primitive `o` at the width `k`. -/
def _root_.Leanto.Denote.FW.prim : FW → String → Prim
  | .u8, o => .uint 8 o | .u16, o => .uint 16 o | .u32, o => .uint 32 o | .u64, o => .uint 64 o
  | .i8, o => .sint 8 o | .i16, o => .sint 16 o | .i32, o => .sint 32 o | .i64, o => .sint 64 o

theorem lookupS_mem {α : Type} : ∀ {l : List (String × α)} {o : String} {f : α}, lookupOp l o = some f → (o, f) ∈ l
  | [], _, _, h => by simp [lookupOp] at h
  | (a, g) :: l, o, f, h => by
    simp only [lookupOp] at h
    split at h
    · rename_i he; cases h; subst he; exact .head _
    · exact .tail _ (lookupS_mem h)

/-- An unsigned primitive on unsigned values (or `of_nat`) reads them as given. -/
theorem uintArms_eq (ap : Val → List Val → EvalM Val) (w : Nat) (o : String) (vs : List Val)
    (h : (∀ v ∈ vs, ∃ b n, v = .uint b n) ∨ o = "of_nat") :
    evalPrimArms ap (.uint w o) vs = evalPrimArms.uintPrim w o vs := by
  unfold evalPrimArms; dsimp only
  congr 1
  unfold evalPrimArms.literalsAs
  rcases h with h | rfl
  · split
    · rfl
    · conv => rhs; rw [← List.map_id vs]
      apply List.map_congr_left
      intro v hv
      obtain ⟨b, n, rfl⟩ := h v hv
      rfl
  · rfl

/-- A signed primitive on signed values (or `of_nat`, `of_int`) reads them as given. -/
theorem sintArms_eq (ap : Val → List Val → EvalM Val) (w : Nat) (o : String) (vs : List Val)
    (h : (∀ v ∈ vs, ∃ b i, v = .sint b i) ∨ o = "of_nat" ∨ o = "of_int") :
    evalPrimArms ap (.sint w o) vs = evalPrimArms.sintPrim w o vs := by
  unfold evalPrimArms; dsimp only
  congr 1
  unfold evalPrimArms.literalsAsSint
  rcases h with h | rfl | rfl
  · split
    all_goals dsimp only
    all_goals first
      | rfl
      | (split
         · rename_i a n
           obtain ⟨b, i, rfl⟩ := h a (by simp)
           rfl
         · rfl)
      | (conv => rhs; rw [← List.map_id vs]
         apply List.map_congr_left
         intro v hv
         obtain ⟨b, i, rfl⟩ := h v hv
         rfl)
  · rfl
  · rfl

theorem int8_ofInt_natCast (n : Nat) : Int8.ofInt (n : Int) = Int8.ofNat n := by
  simp only [Int8.ofInt, Int8.ofNat, BitVec.ofInt_natCast]

theorem int8_ofInt_ofNat (n : Nat) : Int8.ofInt (Int.ofNat n) = Int8.ofNat n := int8_ofInt_natCast n

theorem int16_ofInt_natCast (n : Nat) : Int16.ofInt (n : Int) = Int16.ofNat n := by
  simp only [Int16.ofInt, Int16.ofNat, BitVec.ofInt_natCast]

theorem int16_ofInt_ofNat (n : Nat) : Int16.ofInt (Int.ofNat n) = Int16.ofNat n := int16_ofInt_natCast n

theorem int32_ofInt_natCast (n : Nat) : Int32.ofInt (n : Int) = Int32.ofNat n := by
  simp only [Int32.ofInt, Int32.ofNat, BitVec.ofInt_natCast]

theorem int32_ofInt_ofNat (n : Nat) : Int32.ofInt (Int.ofNat n) = Int32.ofNat n := int32_ofInt_natCast n

theorem int64_ofInt_natCast (n : Nat) : Int64.ofInt (n : Int) = Int64.ofNat n := by
  simp only [Int64.ofInt, Int64.ofNat, BitVec.ofInt_natCast]

theorem int64_ofInt_ofNat (n : Nat) : Int64.ofInt (Int.ofNat n) = Int64.ofNat n := int64_ofInt_natCast n

section
variable {U : Univ}

set_option hygiene false in
/-- The rest of `fixed_op`: the run normalised by `simp`. -/
local macro "fixed_rest" : tactic => `(tactic| (
  simp [UInt8.ofNat_toNat, UInt16.ofNat_toNat, UInt32.ofNat_toNat, UInt64.ofNat_toNat,
    Int8.ofInt_toInt, Int16.ofInt_toInt, Int32.ofInt_toInt, Int64.ofInt_toInt,
    int8_ofInt_ofNat, int16_ofInt_ofNat, int32_ofInt_ofNat, int64_ofInt_ofNat,
    int8_ofInt_natCast, int16_ofInt_natCast, int32_ofInt_natCast, int64_ofInt_natCast,
    -UInt8.toNat_ofNat', -UInt16.toNat_ofNat', -UInt32.toNat_ofNat', -UInt64.toNat_ofNat'] at hr
  obtain ⟨rfl, -⟩ := runM_pure_ok' hr
  first
    | rfl
    | simp [enc, FW.val, FW.ops, mkU, mkS, UInt8.toNat_inj, UInt16.toNat_inj, UInt32.toNat_inj,
        UInt64.toNat_inj, Int8.toInt_inj, Int16.toInt_inj, Int32.toInt_inj, Int64.toInt_inj]))

set_option hygiene false in
/-- One operation of one width: the evaluator's arm is the Lean operation. -/
local macro "fixed_op" : tactic => `(tactic| (
  simp only [encs, enc, FW.val, FW.prim] at hr
  first
    | rw [uintArms_eq _ _ _ _ (by simp)] at hr
    | rw [sintArms_eq _ _ _ _ (by simp)] at hr
  simp only [evalPrimArms.uintPrim, evalPrimArms.sintPrim, uops, sops, mkUOps, mkSOps, uintOf, sintOf,
    natOf, intOf, uintOfNat] at hr
  first
    | (simp only [pure_bind, int8_ofInt_ofNat, int16_ofInt_ofNat, int32_ofInt_ofNat, int64_ofInt_ofNat] at hr
       obtain ⟨rfl, -⟩ := runM_pure_ok' hr
       rfl)
    | fixed_rest))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **An operation of a width is the evaluator's.** -/
theorem denFixedAt_sound {k : FW} {o : String} {t : STy} {ts : List STy} {f : Ts U.M ts → t.T U.M}
    (h : denFixedAt (U := U) k o t = some ⟨ts, f⟩) (ap : Val → List Val → EvalM Val) (x : Ts U.M ts)
    (p : Program) (s s' : EvalState) (v : Val)
    (hr : runM (evalPrimArms ap (k.prim o) (encs U.M ts x)) p s = .ok (v, s')) : v = enc U.M t (f x) := by
  cases t with
  | fixed k' =>
    unfold denFixedAt at h
    by_cases hk : k' = k
    · subst hk
      simp only [↓reduceIte] at h
      cases hb : lookupOp k'.ops.bin o with
      | some g =>
        rw [hb] at h
        simp only [Option.some.injEq, Sigma.mk.injEq] at h
        obtain ⟨rfl, h⟩ := h
        cases h
        have hm := lookupS_mem hb
        cases k' <;> simp [FW.ops, mkU, mkS] at hm <;>
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> subst_vars <;> fixed_op
      | none =>
        rw [hb] at h
        dsimp only at h
        cases hu : lookupOp k'.ops.un o with
        | some g =>
          rw [hu] at h
          simp only [Option.some.injEq, Sigma.mk.injEq] at h
          obtain ⟨rfl, h⟩ := h
          cases h
          have hm := lookupS_mem hu
          cases k' <;> simp [FW.ops, mkU, mkS] at hm <;>
            rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> subst_vars <;> fixed_op
        | none =>
          rw [hu] at h
          dsimp only at h
          by_cases h1 : o = "of_nat"
          · subst h1
            simp only [↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at h
            obtain ⟨rfl, h⟩ := h
            cases h
            cases k'
            · fixed_op
            · fixed_op
            · fixed_op
            · fixed_op
            · fixed_op
            · fixed_op
            · fixed_op
            · fixed_op
          · by_cases h2 : o = "of_int"
            · subst h2
              simp only [h1, ↓reduceIte] at h
              cases k' <;> simp [FW.ops, mkU, mkS] at h <;> obtain ⟨rfl, h⟩ := h <;> cases h <;> fixed_op
            · simp [h1, h2] at h
    · simp [hk] at h
  | bool =>
    unfold denFixedAt at h
    by_cases h1 : o = "eq"
    · subst h1
      simp only [↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases h
      cases k <;> fixed_op
    · by_cases h2 : o = "lt"
      · subst h2
        simp only [h1, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at h
        obtain ⟨rfl, h⟩ := h
        cases h
        cases k <;> fixed_op
      · by_cases h3 : o = "le"
        · subst h3
          simp only [h1, h2, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at h
          obtain ⟨rfl, h⟩ := h
          cases h
          cases k <;> fixed_op
        · simp [h1, h2, h3] at h
  | nat =>
    unfold denFixedAt at h
    by_cases h1 : o = "to_nat"
    · subst h1
      simp only [↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases h
      cases k <;> fixed_op
    · simp [h1] at h
  | int =>
    unfold denFixedAt at h
    by_cases h1 : o = "to_int"
    · subst h1
      simp only [↓reduceIte] at h
      cases k <;> simp [FW.ops, mkU, mkS] at h <;> obtain ⟨rfl, h⟩ := h <;> cases h <;> fixed_op
    · simp [h1] at h
  | string | unit | list _ | option _ | prod _ _ | user _ | array _ | float | char | hmap _ _ | hset _ =>
    simp [denFixedAt] at h

theorem FW.ofU_prim {b : Nat} {k : FW} (h : FW.ofU b = some k) (o : String) : Prim.uint b o = k.prim o := by
  unfold FW.ofU at h
  split at h <;> cases h <;> rfl

theorem FW.ofS_prim {b : Nat} {k : FW} (h : FW.ofS b = some k) (o : String) : Prim.sint b o = k.prim o := by
  unfold FW.ofS at h
  split at h <;> cases h <;> rfl

/-- **A fixed-width primitive is the evaluator's.** -/
theorem denFixed_sound {op : Prim} {t : STy} {ts : List STy} {f : Ts U.M ts → t.T U.M}
    (h : denFixed (U := U) op t = some ⟨ts, f⟩) (ap : Val → List Val → EvalM Val) (x : Ts U.M ts)
    (p : Program) (s s' : EvalState) (v : Val)
    (hr : runM (evalPrimArms ap op (encs U.M ts x)) p s = .ok (v, s')) : v = enc U.M t (f x) := by
  cases op with
  | uint b o =>
    simp only [denFixed] at h
    cases hk : FW.ofU b with
    | none => rw [hk] at h; simp at h
    | some k =>
      rw [hk] at h
      rw [FW.ofU_prim hk] at hr
      exact denFixedAt_sound h ap x p s s' v hr
  | sint b o =>
    simp only [denFixed] at h
    cases hk : FW.ofS b with
    | none => rw [hk] at h; simp at h
    | some k =>
      rw [hk] at h
      rw [FW.ofS_prim hk] at hr
      exact denFixedAt_sound h ap x p s s' v hr
  | _ => simp [denFixed] at h

theorem FW.ofS_bits {b : Nat} {k : FW} (h : FW.ofS b = some k) :
    (k = .i8 ∧ b = 8) ∨ (k = .i16 ∧ b = 16) ∨ (k = .i32 ∧ b = 32) ∨ (k = .i64 ∧ b = 64) := by
  unfold FW.ofS at h
  split at h <;> cases h <;> simp

/-- A signed literal the denotation reads is its value. -/
theorem denLit_sint {b : Nat} {n : Int} {k : FW} {x : (STy.fixed k).T U.M}
    (h : denLit (U := U) (.sint b n) (.fixed k) = some x) : litVal (.sint b n) = enc U.M (.fixed k) x := by
  simp only [denLit] at h
  by_cases hk : FW.ofS b = some k
  · simp only [hk, ↓reduceIte] at h
    rcases FW.ofS_bits hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [FW.ops, mkS] at h <;>
      (split at h
       · rename_i he; cases h; simp only [litVal, enc, FW.val]; rw [he]
       · cases h)
  · simp [hk] at h

end

end Correctness.Transcription
