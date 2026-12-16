import Correctness.Eval.TypingPost

/-!
# Fixed-width primitives keep `HasTy`

`evalPrimArms.uintPrim` and `sintPrim` (the `where` helpers of
`evalPrimArms`, Leanto/IR/EvalPrim.lean) return a value of the type the
check's signature names (`uSig`, `sSig`, Leanto/IR/Typing.lean), whatever their
operands: every `UIntN`/`IntN` value they build is in range (`uops_ranged`,
`sops_ranged`). So does `evalPrimArms` at `.uint`/`.sint`, which runs them
after re-kinding numeral operands (`literalsAs`).
-/

namespace Correctness.Eval.Typing

open Leanto.IR Leanto.IR.Eval Leanto.IR.Typing Correctness.Eval

variable {E : Typing.Env}

theorem sIntIn_ite {b : Nat} (hb : isWidth b = true) (c : Bool) :
    SIntIn b (if c then 1 else 0) := by
  cases c
  · exact sIntIn_zero hb
  · exact sIntIn_one hb

theorem uSig_w {b : Nat} {o : String} (hw : isWidth b = true) : uSig b o = uSigW b o := by
  unfold uSig; rw [hw]; rfl

theorem sSig_w {b : Nat} {o : String} (hw : isWidth b = true) : sSig b o = sSigW b o := by
  unfold sSig; rw [hw]; rfl

theorem post_uintPrim {b : Nat} {o : String} {ts : List Ty} {r : Ty} (h : uSig b o = some (ts, r))
    (args : List Val) : Post (evalPrimArms.uintPrim b o args) (fun v => HasTy E v r) := by
  unfold evalPrimArms.uintPrim
  cases hu : uops b with
  | none => exact post_refuse _ _
  | some u =>
    have ⟨hw, hr⟩ := uops_ranged hu
    rw [uSig_w hw] at h
    dsimp only
    split
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.add _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.sub _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.mul _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.div _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.mod _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.land _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.lor _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.xor _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.shl _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.shr _ _))
    · cases h; exact post_bind_any fun _ => post_pure (.uint _ _ hw (hr.cpl _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.bool _)
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.bool _)
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.bool _)
    · cases h; exact post_bind_any fun _ => post_pure (.nat _)
    · cases h; exact post_bind_any fun _ => post_uintOfNat _ _
    · cases h; exact post_bind_any fun _ => post_sintBitcast _ _ _
    · cases h; exact post_bind_any fun _ => post_sintBitcast _ _ _
    · cases h; exact post_bind_any fun _ => post_sintBitcast _ _ _
    · cases h; exact post_bind_any fun _ => post_sintBitcast _ _ _
    · exact post_refuse _ _

theorem post_sintPrim {b : Nat} {o : String} {ts : List Ty} {r : Ty} (h : sSig b o = some (ts, r))
    (args : List Val) : Post (evalPrimArms.sintPrim b o args) (fun v => HasTy E v r) := by
  unfold evalPrimArms.sintPrim
  cases hu : sops b with
  | none => exact post_refuse _ _
  | some u =>
    have ⟨hw, hr⟩ := sops_ranged hu
    rw [sSig_w hw] at h
    dsimp only
    split
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.add _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.sub _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.mul _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.div _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.mod _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.land _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.lor _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.xor _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.shl _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.shr _ _))
    · cases h; exact post_bind_any fun _ => post_pure (.sint _ _ hw (hr.neg _))
    · cases h; exact post_bind_any fun _ => post_pure (.sint _ _ hw (hr.abs _))
    · cases h; exact post_bind_any fun _ => post_pure (.sint _ _ hw (hr.cpl _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.pow _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.bool _)
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.bool _)
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.bool _)
    · cases h; exact post_bind_any fun _ => post_pure (.int _)
    · cases h; exact post_bind_any fun _ => post_pure (.nat _)
    · cases h; exact post_bind_any fun _ => post_pure (.sint _ _ hw (hr.ofInt _))
    · cases h; exact post_bind_any fun _ => post_pure (.sint _ _ hw (hr.ofInt _))
    · cases h; exact post_bind_any fun c => post_pure (.sint _ _ hw (sIntIn_ite hw c))
    · cases h; exact post_bind_any fun _ => post_pure (.sint _ _ hw (hr.ofInt _))
    · cases h; exact post_bind_any fun _ => post_uintOfNat _ _
    · cases h; exact post_bind_any fun _ => post_sintTo _ _ _
    · cases h; exact post_bind_any fun _ => post_sintTo _ _ _
    · cases h; exact post_bind_any fun _ => post_sintTo _ _ _
    · cases h; exact post_bind_any fun _ => post_sintTo _ _ _
    · exact post_refuse _ _

/-- A `UIntN` primitive keeps `HasTy`, whatever its operands. -/
theorem arm_uint_ty {b : Nat} {o : String} {ts : List Ty} {r : Ty} (h : uSig b o = some (ts, r))
    (ap : Val → List Val → EvalM Val) (args : List Val) :
    Post (evalPrimArms ap (.uint b o) args) (fun v => HasTy E v r) :=
  post_uintPrim h _

/-- An `IntN` primitive keeps `HasTy`, whatever its operands. -/
theorem arm_sint_ty {b : Nat} {o : String} {ts : List Ty} {r : Ty} (h : sSig b o = some (ts, r))
    (ap : Val → List Val → EvalM Val) (args : List Val) :
    Post (evalPrimArms ap (.sint b o) args) (fun v => HasTy E v r) :=
  post_sintPrim h _

end Correctness.Eval.Typing
