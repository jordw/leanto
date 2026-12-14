import Correctness.Target.TS.Sim

/-!
# Link 3, TypeScript: statements, blocks and calls (proofs-0.8)

The simulation of the statements the translator writes (`Leanto/Backend/TSLower.lean`),
built on `sim_pure` (`Sim.lean`): a block of the IR program is simulated by the
statements the translator wrote for it, and a function by its body, by induction
on the call depth the IR evaluator was given (`sim_calls`), so a call of a function
already covered is covered.

The shape of the claim is as for expressions: if the IR evaluator returns, the tree
evaluator, at some depth, returns a host value representing it (`RFlow`).
`goodS` is the checker (a computable `Bool`) of the statements the proof covers; the
coverage report (`leanto-target-ts coverage`) counts with it.
-/

namespace Correctness.Target.TS

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Lower
open Lean (Name)

/-! ## Facts about flows, scopes and blocks -/

theorem Rep.inv_bool {ty : Types} {b : Bool} {t : TVal} (h : Rep ty (.bool b) t) : t = .bool b := by
  cases h; rfl

/-- How a scoped block ends: the bindings it made are dropped. -/
def trimF (env : Eval.Env) : Eval.Flow → Eval.Flow
  | .next e => .next (e.drop (e.length - env.length))
  | .cont e => .cont (e.drop (e.length - env.length))
  | .ret v => .ret v

def trimT (env : Env) : Flow → Flow
  | .next e => .next (e.drop (e.length - env.length))
  | .cont e => .cont (e.drop (e.length - env.length))
  | .brk e => .brk (e.drop (e.length - env.length))
  | .ret v => .ret v

theorem scopedBlock_inv {d : Nat} {env : Eval.Env} {b : List Stmt} {p : Program} {s s' : EvalState}
    {fl : Eval.Flow} (h : runM (scopedBlockD (d + 1) env env b) p s = .ok (fl, s')) :
    ∃ fl0, runM (execBlockD d env b) p s = .ok (fl0, s') ∧ fl = trimF env fl0 := by
  simp only [scopedBlockD] at h
  obtain ⟨fl0, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  refine ⟨fl0, ?_⟩
  cases fl0 <;> simp only at h2 <;> obtain ⟨rfl, rfl⟩ := runM_pure_ok h2 <;> exact ⟨h1, rfl⟩

theorem scopedB_ok {tp : TProg} {n : Nat} {env : Env} {b : List TStmt} {tfl : Flow}
    (h : execBlock tp n env b = some tfl) :
    scopedB tp (n + 1) env env b = some (trimT env tfl) := by
  simp only [scopedB, h]
  cases tfl <;> rfl

theorem rflow_trim {ty : Types} {env : Eval.Env} {tenv : Env} {fl : Eval.Flow} {tfl : Flow}
    (hr : REnv ty env tenv) (h : RFlow ty fl tfl) : RFlow ty (trimF env fl) (trimT tenv tfl) := by
  cases h with
  | next hr' =>
    simp only [trimF, trimT]
    rw [hr'.length_eq, hr.length_eq]; exact RFlow.next (hr'.drop _)
  | cont hr' =>
    simp only [trimF, trimT]
    rw [hr'.length_eq, hr.length_eq]; exact RFlow.cont (hr'.drop _)
  | ret hv => exact RFlow.ret hv

theorem ir_if_inv {d : Nat} {env : Eval.Env} {c : Expr} {t e : List Stmt} {p : Program}
    {s s' : EvalState} {fl : Eval.Flow}
    (h : runM (execStmtD (d + 1) env (.if_ c t e)) p s = .ok (fl, s')) :
    ∃ b s0 s1, runM (evalExprD d env c) p s0 = .ok (.bool b, s1) ∧
      runM (scopedBlockD d env env (if b then t else e)) p s1 = .ok (fl, s') := by
  simp only [execStmtD] at h
  obtain ⟨u, s0, htick, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨cv, s1, hc, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
  cases cv with
  | bool b =>
    cases b
    · exact ⟨false, s0, s1, hc, h3⟩
    · exact ⟨true, s0, s1, hc, h3⟩
  | _ => all_goals exact (runM_failWith_ne h3).elim

theorem ir_block_cons_inv {d : Nat} {env : Eval.Env} {st : Stmt} {rest : List Stmt} {p : Program}
    {s s' : EvalState} {fl : Eval.Flow}
    (h : runM (execBlockD (d + 1) env (st :: rest)) p s = .ok (fl, s')) :
    ∃ fl0 s1, runM (execStmtD d env st) p s = .ok (fl0, s1) ∧
      (∀ e, fl0 = .next e → runM (execBlockD d e rest) p s1 = .ok (fl, s')) ∧
      ((∀ e, fl0 ≠ .next e) → fl = fl0 ∧ s' = s1) := by
  simp only [execBlockD] at h
  obtain ⟨fl0, s1, hst, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  refine ⟨fl0, s1, hst, ?_, ?_⟩
  · intro e he; subst he; exact h2
  · intro hn
    cases fl0 with
    | next e => exact (hn e rfl).elim
    | cont e => obtain ⟨rfl, rfl⟩ := runM_pure_ok h2; exact ⟨rfl, rfl⟩
    | ret v => obtain ⟨rfl, rfl⟩ := runM_pure_ok h2; exact ⟨rfl, rfl⟩

theorem execBlock_single {tp : TProg} {n : Nat} {env : Env} {st : TStmt} :
    execBlock tp (n + 1) env [st] = execStmt tp n env st := by
  simp only [execBlock]
  cases h : execStmt tp n env st with
  | none => rfl
  | some fl => cases fl <;> simp [execBlock]

theorem ir_block_single_inv {d : Nat} {env : Eval.Env} {st : Stmt} {p : Program}
    {s s' : EvalState} {fl : Eval.Flow}
    (h : runM (execBlockD (d + 1) env [st]) p s = .ok (fl, s')) :
    runM (execStmtD d env st) p s = .ok (fl, s') := by
  obtain ⟨fl0, s1, hst, h1, h2⟩ := ir_block_cons_inv h
  cases fl0 with
  | next e =>
    have := h1 e rfl
    simp only [execBlockD] at this
    obtain ⟨rfl, rfl⟩ := runM_pure_ok this
    exact hst
  | cont e => obtain ⟨rfl, rfl⟩ := h2 (by intro e h; cases h); exact hst
  | ret v => obtain ⟨rfl, rfl⟩ := h2 (by intro e h; cases h); exact hst

theorem ir_let_inv {d : Nat} {env : Eval.Env} {n : String} {t : Ty} {e : Expr} {p : Program}
    {s s' : EvalState} {fl : Eval.Flow}
    (h : runM (execStmtD (d + 1) env (.let_ n t e)) p s = .ok (fl, s')) :
    ∃ v s0 s1, runM (evalExprD d env e) p s0 = .ok (v, s1) ∧
      fl = .next ((n, Eval.coerce t v) :: env) := by
  simp only [execStmtD] at h
  obtain ⟨u, s0, htick, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨v, s1, hv, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
  have h4 : runM (pure (Eval.Flow.next ((n, Eval.coerce t v) :: env)) : EvalM Eval.Flow) p s1 = .ok (fl, s') := h3
  obtain ⟨rfl, rfl⟩ := runM_pure_ok h4
  exact ⟨v, s0, _, hv, rfl⟩

theorem ir_return_inv {d : Nat} {env : Eval.Env} {e : Expr} {p : Program}
    {s s' : EvalState} {fl : Eval.Flow}
    (h : runM (execStmtD (d + 1) env (.return_ e)) p s = .ok (fl, s')) :
    ∃ v s1, runM (evalExprD d env e) p s = .ok (v, s1) ∧ fl = .ret v := by
  simp only [execStmtD] at h
  obtain ⟨v, s1, hv, h3⟩ := runM_bind_inv _ _ _ _ _ _ h
  have h4 : runM (pure (Eval.Flow.ret v) : EvalM Eval.Flow) p s1 = .ok (fl, s') := h3
  obtain ⟨rfl, rfl⟩ := runM_pure_ok h4
  exact ⟨v, _, hv, rfl⟩

theorem execBlock_cons_next {tp : TProg} {n : Nat} {env env' : Env} {st : TStmt} {rest : List TStmt}
    (h : execStmt tp n env st = some (.next env')) :
    execBlock tp (n + 1) env (st :: rest) = execBlock tp n env' rest := by
  simp [execBlock, h]

theorem execBlock_cons_other {tp : TProg} {n : Nat} {env : Env} {st : TStmt} {rest : List TStmt}
    {fl : Flow} (h : execStmt tp n env st = some fl) (hn : ∀ e, fl ≠ .next e) :
    execBlock tp (n + 1) env (st :: rest) = some fl := by
  cases fl <;> simp_all [execBlock, h]

theorem lowerB_single {cx : Cx} {st : Stmt} :
    lowerB cx [st] = lowerS cx st := by
  simp [lowerB]

theorem lowerFn_inv {types : Types} {f : FnDecl} {tf : TFn} (h : lowerFn types f = some tf) :
    tf.decl = f ∧ lowerB { types, muts := mutsB [] f.body } f.body = some tf.body ∧
    (∀ pt ∈ f.params, Ty.safe pt.2 = true) ∧ Ty.safe f.ret = true := by
  unfold lowerFn at h
  dsimp only at h
  by_cases hc : ((!f.params.all fun x => Ty.safe x.2) || !Ty.safe f.ret ||
      !((localsOfBlock (f.params.map (·.1)).toArray f.body).toList.eraseDups.length ==
        (localsOfBlock (f.params.map (·.1)).toArray f.body).toList.length)) = true
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hc
    cases hb : lowerB { types := types, muts := mutsB [] f.body } f.body with
    | none => simp [hb] at h
    | some b =>
      simp only [hb, Option.some.injEq] at h
      subst h
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro pt hpt
        have := hc.1.1
        simp only [List.all_eq_true] at this
        exact this pt hpt
      · exact hc.1.2

theorem runM_try_inv {α : Type} {x : EvalM α} {h : Fault → EvalM α} {p : Program} {s : EvalState}
    {r : α × EvalState}
    (hr : runM (tryCatch x h) p s = .ok r) (hne : ∀ e s1 r', runM (h e) p s1 ≠ .ok r') :
    runM x p s = .ok r := by
  cases hx : runM x p s with
  | ok r' => rw [runM_try_ok _ _ p s r' hx] at hr; cases hr; rfl
  | error e => rw [runM_try_error _ _ p s e hx] at hr; exact (hne e s r hr).elim

theorem renv_params {ty : Types} :
    ∀ (ps : List (String × Ty)) (args : List Val) (targs : List TVal),
      (∀ pt ∈ ps, Ty.safe pt.2 = true) → RepL ty args targs → args.length = ps.length →
      REnv ty ((ps.zip args).map fun x => (x.1.1, Eval.coerce x.1.2 x.2))
        ((ps.map (·.1)).zip targs)
  | [], args, targs, _, hr, hl => by
    cases args with
    | nil => cases hr; exact REnv.nil
    | cons _ _ => simp at hl
  | (n, t) :: ps, args, targs, hs, hr, hl => by
    cases hr with
    | nil => simp at hl
    | cons hv hrest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      exact REnv.cons (Rep.coerce (hs (n, t) (by simp)) hv)
        (renv_params ps _ _ (fun pt hpt => hs pt (List.mem_cons_of_mem _ hpt)) hrest hl)

theorem execBlock_nil {tp : TProg} {n : Nat} {env : Env} : execBlock tp n env [] = some (.next env) := by
  cases n <;> rfl

theorem execBlock_append_next {tp : TProg} : ∀ (ts : List TStmt) {n : Nat} {env env' : Env} {tr : List TStmt}
    {m : Nat} {r : Flow}, execBlock tp n env ts = some (.next env') → execBlock tp m env' tr = some r →
    ∃ k, execBlock tp k env (ts ++ tr) = some r
  | [], n, env, env', tr, m, r, h, h2 => by
    rw [execBlock_nil] at h
    cases h
    exact ⟨m, by simpa using h2⟩
  | s :: rest, n, env, env', tr, m, r, h, h2 => by
    cases n with
    | zero => simp [execBlock] at h
    | succ n =>
      simp only [execBlock] at h
      cases hs : execStmt tp n env s with
      | none => rw [hs] at h; simp at h
      | some fl =>
        rw [hs] at h
        cases fl with
        | next e1 =>
          obtain ⟨k, hk⟩ := execBlock_append_next rest h h2
          refine ⟨max n k + 1, ?_⟩
          rw [List.cons_append, execBlock_cons_next (execStmt_mono (Nat.le_max_left n k) hs)]
          exact execBlock_mono (Nat.le_max_right n k) hk
        | cont e1 => simp at h
        | brk e1 => simp at h
        | ret v => simp at h

theorem execBlock_append_other {tp : TProg} : ∀ (ts : List TStmt) {n : Nat} {env : Env} {tr : List TStmt}
    {fl : Flow}, execBlock tp n env ts = some fl → (∀ e, fl ≠ .next e) →
    execBlock tp n env (ts ++ tr) = some fl
  | [], n, env, tr, fl, h, hn => by
    rw [execBlock_nil] at h
    cases h
    exact absurd rfl (hn env)
  | s :: rest, n, env, tr, fl, h, hn => by
    cases n with
    | zero => simp [execBlock] at h
    | succ n =>
      simp only [execBlock] at h
      cases hs : execStmt tp n env s with
      | none => rw [hs] at h; simp at h
      | some fl1 =>
        rw [hs] at h
        cases fl1 with
        | next e1 =>
          have := execBlock_append_other rest h hn (tr := tr)
          simp only [List.cons_append, execBlock, hs]
          exact this
        | cont e1 => cases h; simp [List.cons_append, execBlock, hs]
        | brk e1 => cases h; simp [List.cons_append, execBlock, hs]
        | ret v => cases h; simp [List.cons_append, execBlock, hs]

/-! ## The simulation relations for statements -/

section sims
variable (ty : Types) (tp : TProg) (p : Program) (ok : Name → Prop)

/-- The statement `st` is simulated by the statements `ts`. -/
def StmtSim (st : Stmt) (ts : List TStmt) : Prop :=
  ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow},
    CallsOK ty tp p ok d → REnv ty env tenv → runM (execStmtD d env st) p s = .ok (fl, s') →
    ∃ n tfl, execBlock tp n tenv ts = some tfl ∧ RFlow ty fl tfl

/-- The block `b` is simulated by the statements `tb`. -/
def BlockSim (b : List Stmt) (tb : List TStmt) : Prop :=
  ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow},
    CallsOK ty tp p ok d → REnv ty env tenv → runM (execBlockD d env b) p s = .ok (fl, s') →
    ∃ n tfl, execBlock tp n tenv tb = some tfl ∧ RFlow ty fl tfl

/-- The same for the block run in its own scope (the branch of an `if`). -/
def ScopedSim (b : List Stmt) (tb : List TStmt) : Prop :=
  ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow},
    CallsOK ty tp p ok d → REnv ty env tenv → runM (scopedBlockD d env env b) p s = .ok (fl, s') →
    ∃ n tfl, scopedB tp n tenv tenv tb = some tfl ∧ RFlow ty fl tfl

def ElseSim (b : List Stmt) (te : TElse) : Prop :=
  ∀ {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow},
    CallsOK ty tp p ok d → REnv ty env tenv → runM (scopedBlockD d env env b) p s = .ok (fl, s') →
    ∃ n tfl, execElse tp n tenv te = some tfl ∧ RFlow ty fl tfl

variable {ty tp p ok}

theorem BlockSim.scoped {b : List Stmt} {tb : List TStmt}
    (h : BlockSim ty tp p ok b tb) : ScopedSim ty tp p ok b tb := by
  intro d env tenv s s' fl hk hr hrun
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [scopedBlockD, depthExhausted] using hrun)).elim
  | succ d =>
    obtain ⟨fl0, h1, rfl⟩ := scopedBlock_inv hrun
    obtain ⟨n, tfl, hb, hrf⟩ := h (hk.mono (Nat.le_succ _)) hr h1
    exact ⟨n + 1, _, scopedB_ok hb, rflow_trim hr hrf⟩

theorem BlockSim.elseBlk {b : List Stmt} {tb : List TStmt}
    (h : BlockSim ty tp p ok b tb) : ElseSim ty tp p ok b (.blk tb) := by
  intro d env tenv s s' fl hk hr hrun
  obtain ⟨n, tfl, hb, hrf⟩ := h.scoped hk hr hrun
  exact ⟨n + 1, tfl, by simpa [execElse] using hb, hrf⟩

theorem BlockSim.nil_else {b : List Stmt} (h : BlockSim ty tp p ok b []) :
    ElseSim ty tp p ok b .none := by
  intro d env tenv s s' fl hk hr hrun
  obtain ⟨n, tfl, hb, hrf⟩ := h.scoped hk hr hrun
  cases n with
  | zero => simp [scopedB] at hb
  | succ n =>
    simp only [scopedB, execBlock_nil] at hb
    cases hb
    exact ⟨1, _, rfl, by simpa [trimT] using hrf⟩

theorem BlockSim.nil {b : List Stmt} :
    BlockSim ty tp p ok [] [] := by
  intro d env tenv s s' fl hk hr hrun
  simp only [execBlockD] at hrun
  obtain ⟨rfl, rfl⟩ := runM_pure_ok hrun
  exact ⟨1, _, rfl, RFlow.next hr⟩

theorem BlockSim.cons {st : Stmt} {rest : List Stmt} {ts tr : List TStmt}
    (hs : StmtSim ty tp p ok st ts) (hb : BlockSim ty tp p ok rest tr) :
    BlockSim ty tp p ok (st :: rest) (ts ++ tr) := by
  intro d env tenv s s' fl hk hr h
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [execBlockD, depthExhausted] using h)).elim
  | succ d =>
    obtain ⟨fl0, s1, hst, hnext, hother⟩ := ir_block_cons_inv h
    obtain ⟨n, tfl, hts, hrf⟩ := hs (hk.mono (Nat.le_succ _)) hr hst
    cases hrf with
    | next hr' =>
      obtain ⟨n3, tfl2, hb2, hrf2⟩ := hb (hk.mono (Nat.le_succ _)) hr' (hnext _ rfl)
      obtain ⟨k, hkk⟩ := execBlock_append_next ts hts hb2
      exact ⟨k, tfl2, hkk, hrf2⟩
    | cont hr' =>
      obtain ⟨rfl, rfl⟩ := hother (by intro e h; cases h)
      exact ⟨n, _, execBlock_append_other ts hts (by intro e h; cases h), RFlow.cont hr'⟩
    | ret hv =>
      obtain ⟨rfl, rfl⟩ := hother (by intro e h; cases h)
      exact ⟨n, _, execBlock_append_other ts hts (by intro e h; cases h), RFlow.ret hv⟩

end sims

end Correctness.Target.TS
