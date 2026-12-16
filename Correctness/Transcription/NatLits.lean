import Correctness.Transcription.Basic

/-!
# Link 1: a `Nat` literal operand of an unsigned primitive

The lowering writes `uint64_mul s (lit 6364136223846793005)`: a numeral of a
fixed-width type is a `Nat` literal, which the evaluator's arm reads as a
number of the width (`literalsAs`: `n % 2^bits`), as Lean's `OfNat` instance
does. `denArgsU` (Leanto/Denote.lean) gives such a literal `ofNat n`; here, the
arm on the raw arguments is the arm on what they read as (`uintArms_lits`),
and a successful run of the arms is a run of `evalPrim` (`evalPrim_of_arms`).
-/

namespace Correctness.Transcription

open Leanto.IR Leanto.IR.Eval Leanto.Denote Correctness.Eval

/-- An operand as an unsigned primitive of width `b` reads it (`literalsAs`). -/
def litU (b : Nat) : Val → Val
  | .nat n => .uint b (n % 2 ^ b)
  | .int i => .uint b (Int.toNat (i % 2 ^ b))
  | v => v

theorem litU_litU (b : Nat) (v : Val) : litU b (litU b v) = litU b v := by
  cases v <;> rfl

/-- An unsigned primitive's arm reads its operands through `litU`. -/
theorem uintArms_lits (ap : Val → List Val → EvalM Val) (b : Nat) (o : String) (ho : o ≠ "of_nat")
    (vs : List Val) : evalPrimArms ap (.uint b o) vs = evalPrimArms ap (.uint b o) (vs.map (litU b)) := by
  unfold evalPrimArms; dsimp only
  congr 1
  unfold evalPrimArms.literalsAs
  have hb : (o == "of_nat") = false := by simpa using ho
  simp only [hb, Bool.false_eq_true, ↓reduceIte, List.map_map]
  congr 1
  funext v
  cases v <;> rfl

theorem evalPrim_of_arms (ap : Val → List Val → EvalM Val) (op : Prim) (vs : List Val) (p : Program)
    (s : EvalState) (r : Val × EvalState) (h : runM (evalPrimArms ap op vs) p s = .ok r) :
    runM (evalPrim ap op vs) p s = .ok r := by
  unfold evalPrim
  exact runM_try_ok _ _ p s r h

theorem natLitsOf_some {op : Prim} {b : Nat} (h : natLitsOf op = some b) :
    ∃ o, op = .uint b o ∧ o ≠ "of_nat" := by
  unfold natLitsOf at h
  split at h
  · rename_i b' o
    split at h
    · simp at h
    · rename_i ho; cases h; exact ⟨o, rfl, ho⟩
  · simp at h

theorem lit_run {d : Nat} {env : Env} {l : Lit} {p : Program} {s s' : EvalState} {v : Val}
    (h : runM (evalExprD d env (.lit l)) p s = .ok (v, s')) : v = litVal l := by
  cases d with
  | zero => simp only [evalExprD, depthExhausted] at h; exact (runM_failWith_ne h).elim
  | succ d =>
    simp only [evalExprD] at h
    exact (runM_pure_ok' h).1

section
variable {U : Univ}

/-- A value of a fixed width reads as itself. -/
theorem litU_enc (b : Nat) (w : FW) (x : (STy.fixed w).T U.M) :
    litU b (enc U.M (.fixed w) x) = enc U.M (.fixed w) x := by
  cases w <;> rfl

/-- The literal `n` at the unsigned width of `b` bits reads as its `ofNat`. -/
theorem litU_nat {b : Nat} {w : FW} (hw : FW.ofU b = some w) (n : Nat) :
    litU b (.nat n) = enc U.M (.fixed w) (w.ops.ofNat n) := by
  unfold FW.ofU at hw
  split at hw <;> simp only [Option.some.injEq, reduceCtorEq] at hw <;> subst hw <;>
    simp [litU, enc, FW.val, FW.ops, mkU]

end

end Correctness.Transcription
