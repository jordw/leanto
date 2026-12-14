import Correctness.Passes.MachineStack

/-!
# Machine: the dispatch chain and the loop (proofs-0.8 M3)

`Machine.machine` ends in `loop dispatch`, where `dispatch` is an `if` chain on `pc` over
the states (`if pc == 0 then state0 else if pc == 1 then state1 else … else stateN`: the
last state is the `else`). Here:

* `dispatch_eq_chain`: the fold `machine` writes is the chain `chain pc states 0`;
* `run_chain`: with `pc` holding `j`, the chain runs state `j`, after the `if`s above it
  (`min (j + 1) (n - 1)` ticks), and a scope that ends drops what the state bound;
* `run_loop_iter`, `run_loop_ret`: one trip round the loop: the chain's flow is `continue`
  (the next trip starts from its environment) or `return` (the loop's flow).

What a state does to the environment is `MachineStack.lean`'s: pushes, pops, `run_jump`,
`run_back`, `run_ret_empty`.
-/

namespace Correctness.Passes

open Leanto.IR Leanto.IR.Eval Correctness.Eval Leanto.IR.Machine

/-- The `if` chain over the states, from number `i`: a state is the `else` of the one before
it, and the last is the final `else` (a chain with no code gives the state itself). -/
def chain (pc : String) : List (List Stmt) → Nat → List Stmt
  | [], _ => []
  | b :: rest, i =>
    if (chain pc rest (i + 1)).isEmpty then b
    else [.if_ (.prim .n53_eq [.var pc, lit i]) b (chain pc rest (i + 1))]

theorem dispatchOf_eq (pc : String) :
    ∀ (states : List (List Stmt)) (k : Nat), dispatchOf pc states k = chain pc states k
  | [], k => rfl
  | b :: rest, k => by
    have ih := dispatchOf_eq pc rest (k + 1)
    unfold dispatchOf at ih ⊢
    rw [List.zipIdx_cons, List.reverse_cons, List.foldl_append, ih]
    simp [chain]

/-! ## Running the chain -/

/-- The ticks of the `if`s above state `j` of `n` states. -/
def chainTicks (n j : Nat) : Nat := if j + 1 < n then j + 1 else n - 1

theorem trimFlow_idem (env : Env) (fl : Flow) : trimFlow env (trimFlow env fl) = trimFlow env fl := by
  cases fl <;> simp [trimFlow, List.length_drop] <;> omega

theorem ofNat_val_of_le {k : Nat} (h : k ≤ Leanto.max53) : (Leanto.Nat53.ofNat k).val = k := by
  simp [Leanto.Nat53.ofNat, Nat.min_eq_left h]

theorem chain_ne_nil (pc : String) :
    ∀ (bs : List (List Stmt)) (i : Nat), (∀ b ∈ bs, b ≠ []) → bs ≠ [] → chain pc bs i ≠ []
  | [], _, _, h => absurd rfl h
  | b :: rest, i, hne, _ => by
    unfold chain
    split
    · exact hne b (by simp)
    · simp

theorem eval_n53_eq (p : Program) (apply : Val → List Val → EvalM Val) (a b : Nat) (s : EvalState) :
    runM (evalPrim apply .n53_eq [.nat a, .nat b]) p s = .ok (.bool (decide (a = b)), s) := rfl

section Chain

variable {p : Program} (hM : DepthMono)
include hM

theorem run_chain (pc : String) (env : Env) :
    ∀ (bs : List (List Stmt)) (i j : Nat) (s s2 : EvalState) (fl : Flow),
      (∀ b ∈ bs, b ≠ []) → (hj : j < bs.length) → i + bs.length ≤ Leanto.max53 →
      env.lookup pc = some (.nat (i + j)) → chainTicks bs.length j ≤ s.fuel →
      RunB p env (bs[j]) (tickN (chainTicks bs.length j) s) fl s2 →
      RunScoped p env env (chain pc bs i) s (trimFlow env fl) s2
  | [], i, j, s, s2, fl, _, hj, _, _, _, _ => absurd hj (by simp)
  | b :: rest, i, j, s, s2, fl, hne, hj, hmax, hpc, hf, hrun => by
    by_cases hr : rest = []
    · subst hr
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      have hc : chain pc [b] i = b := by simp [chain]
      rw [hc]
      have h0 : tickN (chainTicks [b].length 0) s = s := by simp [chainTicks, tickN]
      rw [h0] at hrun
      exact RunScoped.of_block hrun
    · have hrne : chain pc rest (i + 1) ≠ [] := chain_ne_nil pc rest (i + 1) (fun x hx => hne x (by simp [hx])) hr
      have hc : chain pc (b :: rest) i =
          [.if_ (.prim .n53_eq [.var pc, lit i]) b (chain pc rest (i + 1))] := by
        have : ¬ (chain pc rest (i + 1)).isEmpty = true := by simpa using hrne
        show (if (chain pc rest (i + 1)).isEmpty then b else _) = _
        rw [if_neg this]
      rw [hc]
      have hlen : 2 ≤ (b :: rest).length := by
        cases rest with
        | nil => exact absurd rfl hr
        | cons _ _ => simp
      have hs0 : s.fuel ≠ 0 := by
        have : 1 ≤ chainTicks (b :: rest).length j := by unfold chainTicks; split <;> omega
        omega
      have hi : i ≤ Leanto.max53 := by simp at hmax; omega
      have hlitv : (Leanto.Nat53.ofNat i).val = i := ofNat_val_of_le hi
      have hvar : RunE p env (.var pc) (tickS s) (.nat (i + j)) (tickS s) := RunE.var _ hpc (by simp)
      have hlit := run_lit (p := p) env i (tickS s)
      rw [hlitv] at hlit
      suffices hblk : RunB p env [.if_ (.prim .n53_eq [.var pc, lit i]) b (chain pc rest (i + 1))]
          (s) (trimFlow env fl) s2 by
        have := RunScoped.of_block (outer := env) hblk
        rwa [trimFlow_idem] at this
      cases j with
      | zero =>
        have hcond : RunE p env (.prim .n53_eq [.var pc, lit i]) (tickS s) (.bool true) (tickS s) :=
          RunE.prim2 hM (by simpa using hvar) hlit (fun apply => by rw [eval_n53_eq]; simp) (by simp [Strict])
        have hbr : RunScoped p env env b (tickS s) (trimFlow env fl) s2 := by
          have h1 : tickN (chainTicks (b :: rest).length 0) s = tickS s := by
            have hct : chainTicks (b :: rest).length 0 = 1 := by unfold chainTicks; split <;> omega
            rw [hct]; rfl
          have hrun' := hrun
          simp only [List.getElem_cons_zero] at hrun'
          rw [h1] at hrun'
          exact RunScoped.of_block hrun'
        exact RunB.last (RunS.if_ hM (b := true) hs0 hcond hbr)
      | succ j' =>
        have hne' : i + (j' + 1) ≠ i := by omega
        have hcond : RunE p env (.prim .n53_eq [.var pc, lit i]) (tickS s) (.bool false) (tickS s) :=
          RunE.prim2 hM (by simpa [Nat.add_assoc] using hvar) hlit
            (fun apply => by rw [eval_n53_eq]; simp) (by simp [Strict])
        have hbr : RunScoped p env env (chain pc rest (i + 1)) (tickS s) (trimFlow env fl) s2 := by
          have hj' : j' < rest.length := by simp at hj; omega
          have hticks : chainTicks (b :: rest).length (j' + 1) = 1 + chainTicks rest.length j' := by
            simp only [chainTicks, List.length_cons]; split <;> split <;> omega
          have hrun' : RunB p env (rest[j']) (tickN (chainTicks rest.length j') (tickS s)) fl s2 := by
            have := hrun
            simp only [List.getElem_cons_succ] at this
            rw [hticks, ← tickN_add] at this
            simpa [tickN_one] using this
          exact run_chain pc env rest (i + 1) j' (tickS s) s2 fl (fun x hx => hne x (by simp [hx])) hj'
            (by simp at hmax; omega) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hpc)
            (by simp [tickS]; rw [hticks] at hf; omega) hrun'
        exact RunB.last (RunS.if_ hM (b := false) hs0 hcond hbr)

/-- One trip of the loop: from environment `env` and state `s`, with `pc` holding the number of
state `j`, state `j` runs (after the `if`s above it) to the flow `fl`, ending in `s1`. -/
def TripAt (p : Program) (pc : String) (bs : List (List Stmt)) (i : Nat) (env : Env) (s : EvalState)
    (fl : Flow) (s1 : EvalState) : Prop :=
  (∀ b ∈ bs, b ≠ []) ∧ i + bs.length ≤ Leanto.max53 ∧ s.fuel ≠ 0 ∧
    ∃ (j : Nat) (hj : j < bs.length), env.lookup pc = some (.nat (i + j)) ∧
      chainTicks bs.length j ≤ (tickS s).fuel ∧
      RunB p env (bs[j]) (tickN (chainTicks bs.length j) (tickS s)) fl s1

theorem TripAt.scoped {pc : String} {bs : List (List Stmt)} {i : Nat} {env : Env} {s s1 : EvalState}
    {fl : Flow} (h : TripAt p pc bs i env s fl s1) :
    RunScoped p env env (chain pc bs i) (tickS s) (trimFlow env fl) s1 := by
  obtain ⟨hne, hmax, _, j, hj, hpc, hf, hrun⟩ := h
  exact run_chain hM pc env bs i j (tickS s) s1 fl hne hj hmax hpc hf hrun

/-- A trip that returns ends the loop with the value. -/
theorem loop_ret {pc : String} {bs : List (List Stmt)} {i : Nat} {env : Env} {s s1 : EvalState}
    {v : Val} (h : TripAt p pc bs i env s (.ret v) s1) :
    RunLoop p env (chain pc bs i) s (.ret v) s1 :=
  RunLoop.ret h.2.2.1 (by simpa [trimFlow] using TripAt.scoped hM h)

/-- A trip that continues starts the next from the environment it left, without what the state
bound. -/
theorem loop_cont {pc : String} {bs : List (List Stmt)} {i : Nat} {env e : Env} {s s1 s2 : EvalState}
    {fl : Flow} (h : TripAt p pc bs i env s (.cont e) s1)
    (hrest : RunLoop p (e.drop (e.length - env.length)) (chain pc bs i) s1 fl s2) :
    RunLoop p env (chain pc bs i) s fl s2 :=
  RunLoop.cont hM h.2.2.1 (by simpa [trimFlow] using TripAt.scoped hM h) hrest

end Chain

end Correctness.Passes
