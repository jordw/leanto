import Lean

/-!
# `leanto_align`: equal lambdas made the same (translation validation, M2)

A source's `xs.foldl (fun acc (k, v) => match acc, v with …) init` and its
transcription's `List.foldl (fun acc x => let v := x.2; match acc with …) init xs`
pass the same function to the same library function, written two ways. Rewriting
and case splitting do not reach inside a lambda, so the equation of the two calls
is stuck there.

`leanto_align tac` pairs the closed lambdas the two sides of an equation pass at
the same argument of the same constant (`List.foldl`'s first), when each side has
exactly one such lambda there; proves each pair equal with `tac` (given the
equation of the two lambdas, typically `funext` then case splits); and rewrites
the left one into the right one. It fails if no pair is proved. It adds no
assumption: each rewrite is by a proof `tac` produced, which the kernel checks
with the rest (Leanto/Validate.lean, the normal-form rungs).
-/

namespace Correctness.Validate.Align

open Lean Meta Elab Tactic

/-- The closed lambdas `e` passes as arguments of constants' applications, with
the constant and the argument's position. -/
partial def lambdaArgs (e : Expr) (acc : Array (Name × Nat × Expr) := #[]) :
    Array (Name × Nat × Expr) :=
  match e with
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let acc := match fn with
      | .const c _ => (args.zipIdx).foldl (fun acc (a, i) =>
          if a.isLambda && !a.hasLooseBVars then acc.push (c, i, a) else acc) acc
      | _ => lambdaArgs fn acc
    args.foldl (fun acc a => lambdaArgs a acc) acc
  | .lam _ d b _ | .forallE _ d b _ => lambdaArgs b (lambdaArgs d acc)
  | .letE _ t v b _ => lambdaArgs b (lambdaArgs v (lambdaArgs t acc))
  | .mdata _ b => lambdaArgs b acc
  | .proj _ _ b => lambdaArgs b acc
  | _ => acc

/-- `leanto_align tac`: see the module doc. -/
syntax (name := leantoAlign) "leanto_align " tacticSeq : tactic

@[tactic leantoAlign] def evalAlign : Tactic := fun stx => do
  let tac := stx[1]
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some (_, l, r) := t.eq? | throwError "leanto_align: the goal is not an equation"
    let ls := lambdaArgs l
    let rs := lambdaArgs r
    let mut goal := g
    let mut changed := false
    for (c, i, a) in ls do
      let here := fun (xs : Array (Name × Nat × Expr)) => xs.filter fun (c', i', _) => c' == c && i' == i
      let (#[_], #[(_, _, b)]) := (here ls, here rs) | continue
      if a == b then continue
      unless ← isDefEq (← inferType a) (← inferType b) do continue
      let m ← mkFreshExprMVar (← mkEq a b)
      let ok ← try
          let gs ← Tactic.run m.mvarId! (evalTactic tac)
          pure gs.isEmpty
        catch _ => pure false
      unless ok do continue
      try
        let res ← goal.rewrite (← goal.getType) (← instantiateMVars m)
        goal ← goal.replaceTargetEq res.eNew res.eqProof
        changed := true
      catch _ => continue
    unless changed do throwError "leanto_align: no pair of lambdas proved equal"
    -- the two sides may now be the same
    try
      withReducible goal.refl
      replaceMainGoal []
    catch _ => replaceMainGoal [goal]

/-- `leanto_lambdas`: `leanto_align` at every depth. Each pair of lambdas is
introduced (`funext`) and closed by splitting the left one's `match` or `if`
and rewriting the other side by the case's equation (or `simp_all`), or by
`leanto_lambdas` on the lambdas inside it: the
source's `fun a b => match f a b with | some i => … | none => …` against the
transcription's same match with its arms in another order, under
`Array.all`, which `rfl` does not see through. -/
syntax (name := leantoLambdas) "leanto_lambdas" : tactic

macro_rules
  | `(tactic| leanto_lambdas) =>
    `(tactic| leanto_align (funext; first
        | (split <;> (rename_i h; simp only [h]); done)
        | (split <;> simp_all; done)
        | (simp_all; done)
        | (leanto_lambdas; done)))

end Correctness.Validate.Align
