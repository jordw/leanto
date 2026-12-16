import Correctness.Transcription.Basic

/-!
# Link 1: a binding an expression does not read

`declare n` binds `n` to `.undef` until a branch assigns it
(Leanto/IR/Eval.lean, `execStmtD`). An expression that reads no local `n`
and makes no closure (`Denote.freshE`) evaluates the same with that binding
in front of its environment: the lemma that lets the denotation of a
branch's assignments and conditions (`Denote.denV`) read the context without
`n`.
-/

namespace Correctness.Transcription

open Leanto.IR Leanto.IR.Eval Leanto.Denote

theorem freshEs_mem {n : String} : ∀ {es : List Expr}, freshE.freshEs n es = true → ∀ e ∈ es, freshE n e = true
  | [], _, _, h => by cases h
  | e :: es, h, a, ha => by
    simp only [freshE.freshEs, Bool.and_eq_true] at h
    cases ha with
    | head => exact h.1
    | tail _ ha => exact freshEs_mem h.2 a ha

theorem freshFs_mem {n : String} : ∀ {fs : List (String × Expr)}, freshE.freshFs n fs = true →
    ∀ f ∈ fs, freshE n f.2 = true
  | [], _, _, h => by cases h
  | (_, e) :: fs, h, a, ha => by
    simp only [freshE.freshFs, Bool.and_eq_true] at h
    cases ha with
    | head => exact h.1
    | tail _ ha => exact freshFs_mem h.2 a ha

theorem mapM_congr_mem {α β : Type} {f g : α → EvalM β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a (List.mem_cons_self ..),
      mapM_congr_mem (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- **A fresh expression ignores the binding of `n`.** -/
theorem evalExprD_fresh (n : String) (w : Val) :
    ∀ (d : Nat) (env : Env) (e : Expr), freshE n e = true → evalExprD d ((n, w) :: env) e = evalExprD d env e
  | 0, _, _, _ => by simp [evalExprD]
  | d + 1, env, e, he => by
    have ih := evalExprD_fresh n w d env
    cases e with
    | var m =>
      simp only [freshE, bne_iff_ne, ne_eq] at he
      have hb : (m == n) = false := by simpa using he
      simp only [evalExprD, lookupVar, List.lookup, hb]
    | lit l => simp only [evalExprD]
    | call f args =>
      simp only [freshE] at he
      simp only [evalExprD, mapM_congr_mem (fun a ha => ih a (freshEs_mem he a ha))]
    | prim op args =>
      simp only [freshE] at he
      have hm := fun a ha => ih a (freshEs_mem he a ha)
      unfold evalExprD
      dsimp only
      split <;> rename_i heq <;> cases heq
      · rw [hm _ (by simp), hm _ (by simp)]
      · rw [hm _ (by simp), hm _ (by simp)]
      · rw [mapM_congr_mem hm]
    | apply f args =>
      simp only [freshE, Bool.and_eq_true] at he
      simp only [evalExprD, ih f he.1, mapM_congr_mem (fun a ha => ih a (freshEs_mem he.2 a ha))]
    | field e f =>
      simp only [freshE] at he
      simp only [evalExprD, ih e he]
    | construct ty c args =>
      simp only [freshE] at he
      simp only [evalExprD]
      congr 1
      apply mapM_congr_mem
      intro a ha
      rw [ih a.2 (freshFs_mem he a ha)]
    | lambda ps ret body => simp [freshE] at he

end Correctness.Transcription
