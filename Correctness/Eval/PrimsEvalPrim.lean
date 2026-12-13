import Correctness.Eval.PrimsDispatch

/-!
# `evalPrim` is fuel-monotone (proposals/proofs-0.8.md, M1)

`evalPrim apply p args` (Leanto/IR/EvalPrim.lean) runs the arms, and on a
"no such arm" refusal probes the arities 0..6 (`probeArity`) to tell an arity
error from a kind error. The arms are `GoodAt` (`PrimsDispatch.lean`). The
probes run the arms on placeholders (`.undef`), and only the handler is left:

* `goodAt_tryCatch`: a `try` whose body and handler are `GoodAt` is `GoodAt`,
  when a fuel fault is never caught (the handler rethrows it).
* `probeArity_run`: a probe always returns, with the state it was given, and
  its answer is `probeOf` the arms' result on the placeholders.
* `goodAt_probe`: the probe is `GoodAt`, given `ProbeZero`: on placeholders the
  arms at depth zero do not run out of depth. This is the one hypothesis left in
  this file (see `ProbeZero`).
-/

namespace Correctness.Eval

open Leanto.IR Leanto.IR.Eval

/-- The probe's answer from the arms' result: an arm ran (any result, or an
error that is not "no such arm") is `true`. -/
def probeOf {α : Type} : Res α → Bool
  | .ok _ => true
  | .error e => !isNoMeaningFault e

theorem probeOf_shiftR {α : Type} (r : Res α) (k : Nat) : probeOf (shiftR r k) = probeOf r := by
  cases r with
  | error e => rfl
  | ok x => obtain ⟨a, s1⟩ := x; rfl

/-- The probe's body without the state save and restore. -/
def probeCore (G : Val → List Val → EvalM Val) (p : Prim) (k : Nat) : EvalM (PUnit × Bool) :=
  tryCatch (do let _ ← evalPrimArms G p (List.replicate k .undef); pure ((), true))
    (fun e => pure ((), !isNoMeaningFault e))

theorem probeArity_eq (G : Val → List Val → EvalM Val) (p : Prim) (k : Nat) :
    probeArity G p k = (do let saved ← get; let r ← probeCore G p k; set saved; pure r.2) := by
  unfold probeArity probeCore
  rfl

/-- A probe always returns, with the state it was given; its answer is `probeOf`
the arms' result on the placeholders. -/
theorem probeArity_run (G : Val → List Val → EvalM Val) (p : Prim) (k : Nat) (prog : Program)
    (s : EvalState) :
    runM (probeArity G p k) prog s =
      .ok (probeOf (runM (evalPrimArms G p (List.replicate k .undef)) prog s), s) := by
  rw [probeArity_eq, runM_bind_ok get _ prog s s s (runM_get prog s)]
  cases hX : runM (evalPrimArms G p (List.replicate k .undef)) prog s with
  | ok r =>
    obtain ⟨v, s1⟩ := r
    have hc : runM (probeCore G p k) prog s = .ok (((), true), s1) := by
      unfold probeCore
      apply runM_try_ok
      rw [runM_bind_ok _ _ prog s v s1 hX]
      rfl
    rw [runM_bind_ok _ _ prog s _ _ hc, runM_bind_ok (set s) _ prog s1 () s (runM_set prog s1 s)]
    rfl
  | error e =>
    have hc : runM (probeCore G p k) prog s = .ok (((), !isNoMeaningFault e), s) := by
      unfold probeCore
      rw [runM_try_error _ _ prog s e (by rw [runM_bind_error _ _ prog s e hX])]
      rfl
    rw [runM_bind_ok _ _ prog s _ _ hc, runM_bind_ok (set s) _ prog s () s (runM_set prog s s)]
    rfl

/-- The probe of a family `G` that is `GoodAt` at every closure call, given that
its arms at depth zero never run out of depth on the placeholders (`hZ`). -/
theorem goodAt_probe {G : Nat → Val → List Val → EvalM Val} {n : Nat}
    (hG : ∀ f xs, GoodAt (fun j => G j f xs) n) (p : Prim) (k : Nat)
    (hZ : ∀ (prog : Program) (s : EvalState),
      NF (runM (evalPrimArms (G 0) p (List.replicate k .undef)) prog s)) :
    GoodAt (fun j => probeArity (G j) p k) n := by
  intro d d' prog s kk _ _ _
  have hX := evalPrimArms_good G hG p (List.replicate k .undef)
  -- the arms at any depth, with no extra fuel, are the arms at depth zero
  have hsame : ∀ q prog s, runM (evalPrimArms (G q) p (List.replicate k .undef)) prog s
      = runM (evalPrimArms (G 0) p (List.replicate k .undef)) prog s := by
    intro q prog s
    have h := hX 0 q prog s 0 (Nat.zero_le _) (Nat.zero_le _) (hZ prog s)
    have hs : shiftS s 0 = s := by simp [shiftS]
    rw [hs] at h
    have hr : ∀ r : Res Val, shiftR r 0 = r := by
      intro r; cases r with
      | error e => rfl
      | ok x => obtain ⟨a, s1⟩ := x; simp [shiftR, shiftS]
    rw [hr] at h
    exact h
  rw [probeArity_run, probeArity_run, hsame d, hsame d']
  have hk := hX 0 0 prog s kk (Nat.zero_le _) (Nat.zero_le _) (hZ prog s)
  dsimp only at hk
  rw [hk, probeOf_shiftR]
  rfl

end Correctness.Eval

namespace Correctness.Eval

open Leanto.IR Leanto.IR.Eval

/-- A `try` whose body is `GoodAt` and whose handler is `GoodAt` at every fault,
provided the handler does not catch a fuel fault (`hF`: a fuel fault out of the
handler is not fuel-free). -/
theorem goodAt_tryCatch {α : Type} {X : Nat → EvalM α} {H : Nat → Fault → EvalM α} {n : Nat}
    (hX : GoodAt X n) (hH : ∀ e, GoodAt (fun j => H j e) n)
    (hF : ∀ j e, IsFuelFault e → ∀ (p : Program) (s : EvalState), ¬ NF (runM (H j e) p s)) :
    GoodAt (fun j => tryCatch (X j) (H j)) n := by
  intro d d' p s k hdn hdd hNF
  cases hr : runM (X d) p s with
  | error e =>
    by_cases hfe : IsFuelFault e
    · exfalso
      apply hF d e hfe p s
      rw [← runM_try_error (X d) (H d) p s e hr]
      exact hNF
    · have hNFx : NF (runM (X d) p s) := by
        intro e' he' hf
        rw [hr] at he'
        cases he'
        exact hfe hf
      have h1 := hX d d' p s k hdn hdd hNFx
      rw [hr] at h1
      simp only [shiftR] at h1
      have hNFh : NF (runM (H d e) p s) := by
        rw [← runM_try_error (X d) (H d) p s e hr]
        exact hNF
      have h2 := hH e d d' p s k hdn hdd hNFh
      rw [runM_try_error (X d') (H d') _ _ e h1, runM_try_error (X d) (H d) p s e hr]
      exact h2
  | ok r =>
    obtain ⟨a, s1⟩ := r
    have h1 := hX d d' p s k hdn hdd (fun e he => by rw [hr] at he; cases he)
    rw [hr] at h1
    simp only [shiftR] at h1
    rw [runM_try_ok _ _ p (shiftS s k) _ h1, runM_try_ok _ _ p s (a, s1) hr]
    rfl

/-- The loop of `evalPrim`'s handler, as `Leanto/IR/EvalPrim.lean` writes it:
the handler of a refusal that is "no such arm" probes the arities. -/
def probeLoop (apply : Val → List Val → EvalM Val) (p : Prim) (args : List Val) (e : Fault) :
    EvalM Val := do
  if !isNoMeaningFault e then throw e
  else
    let mut found : Option Nat := none
    for k in [0, 1, 2, 3, 4, 5, 6] do
      if found.isNone && (← probeArity apply p k) then found := some k
    match found with
    | some k =>
      if k == args.length then throw e
      else failWith s!"{p.name} takes {k} arguments, given {args.length}"
    | none => throw e

theorem evalPrim_eq (apply : Val → List Val → EvalM Val) (p : Prim) (args : List Val) :
    evalPrim apply p args = tryCatch (evalPrimArms apply p args) (probeLoop apply p args) := by
  unfold evalPrim probeLoop
  rfl

/-- A fuel fault is rethrown by `probeLoop`, whatever the arms do. -/
theorem probeLoop_fuel (apply : Val → List Val → EvalM Val) (p : Prim) (args : List Val) (e : Fault)
    (he : IsFuelFault e) (prog : Program) (s : EvalState) :
    runM (probeLoop apply p args e) prog s = .error e := by
  have hn : isNoMeaningFault e = false := by
    obtain ⟨hk, _⟩ := he
    have hkr : (FaultKind.failed == FaultKind.refused) = false := rfl
    simp [isNoMeaningFault, hk, hkr]
  unfold probeLoop
  rw [hn]
  rfl

/-- The handler of `evalPrim` is `GoodAt`, given `ProbeZero`'s instance for the
probe's placeholders. -/
theorem goodAt_probeLoop {G : Nat → Val → List Val → EvalM Val} {n : Nat}
    (hG : ∀ f xs, GoodAt (fun j => G j f xs) n) (p : Prim) (args : List Val)
    (hZ : ∀ (k : Nat) (prog : Program) (s : EvalState),
      NF (runM (evalPrimArms (G 0) p (List.replicate k .undef)) prog s)) (e : Fault) :
    GoodAt (fun j => probeLoop (G j) p args e) n := by
  unfold probeLoop
  split
  · exact goodAt_const (equiv_throw _) n
  · refine goodAt_bind (goodAt_forIn_list ?_ [0, 1, 2, 3, 4, 5, 6] none) (fun found => ?_)
    · intro k r
      refine goodAt_bind (goodAt_probe hG p k (hZ k)) (fun c => ?_)
      split
      · exact goodAt_const (equiv_pure _) n
      · exact goodAt_const (equiv_pure _) n
    · dsimp only
      repeat' split
      all_goals first
        | exact goodAt_const (equiv_throw _) n
        | exact goodAt_const (equiv_failWith _) n

/-- The one hypothesis left (see the module comment): on placeholders, the arms
of a primitive never run out of depth at depth zero. Every arm checks its data
arguments before it calls a closure, and a placeholder fails those checks, so
no closure runs; this is a per-arm fact not yet proved (the arms are in
`PrimsArms*.lean`). -/
def ProbeZero : Prop :=
  ∀ (p : Prim) (k : Nat) (prog : Program) (s : EvalState),
    NF (runM (evalPrimArms (applyValD 0) p (List.replicate k .undef)) prog s)

/-- `evalPrim` is `GoodAt` in the depth index of its closure calls: the arms
(`evalPrimArms_good`), then the handler (`goodAt_probeLoop`), with `ProbeZero`
for the probes. -/
theorem evalPrim_good (hZ : ProbeZero) {n : Nat}
    (hA : ∀ (f : Val) (xs : List Val), GoodAt (fun j => applyValD j f xs) n)
    (p : Prim) (args : List Val) :
    GoodAt (fun j => evalPrim (applyValD j) p args) n := by
  have hE : (fun j => evalPrim (applyValD j) p args)
      = fun j => tryCatch (evalPrimArms (applyValD j) p args) (probeLoop (applyValD j) p args) :=
    funext fun j => evalPrim_eq _ _ _
  rw [hE]
  refine goodAt_tryCatch (evalPrimArms_good _ hA p args)
    (fun e => goodAt_probeLoop hA p args (fun k prog s => hZ p k prog s) e) ?_
  intro j e he prog s hNF
  rw [probeLoop_fuel _ _ _ e he prog s] at hNF
  exact hNF e rfl he

end Correctness.Eval
