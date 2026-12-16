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

theorem BlockSim.nil :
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

/-! ## Inversion of the translator on statements -/

theorem lowerS_let {cx : Cx} {n : String} {t : Ty} {e : Expr} {ts : List TStmt}
    (h : lowerS cx (.let_ n t e) = some ts) :
    Ty.safe t = true ∧ ∃ re a x, lowerE cx e = some re ∧ ts = [.const n true a x] ∧
      (x = wrapP re 1 ∨ x = TExpr.cast (wrapP re 1) t) := by
  simp only [lowerS] at h
  by_cases hc : (!Ty.safe t || cx.muts.contains n) = true
  · rw [if_pos hc] at h; cases h
  · have hc' : (!Ty.safe t || cx.muts.contains n) = false := by simpa using hc
    rw [if_neg hc] at h
    have hsafe : Ty.safe t = true := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hc'; exact hc'.1
    refine ⟨hsafe, ?_⟩
    cases hle : lowerE cx e with
    | none => simp [hle] at h
    | some re =>
      simp only [hle, Option.bind_some] at h
      obtain ⟨a, x, rfl, hx⟩ : ∃ a x, ts = [TStmt.const n true a x] ∧
          (x = wrapP re 1 ∨ x = TExpr.cast (wrapP re 1) t) := by
        generalize annotFor cx t e = ac at h
        obtain ⟨annot, cast⟩ := ac
        refine ⟨annot, _, (Option.some.inj h).symm, ?_⟩
        by_cases hcast : cast = true
        · simp [hcast]
        · simp [hcast]
      exact ⟨re, a, x, rfl, rfl, hx⟩

theorem lowerS_return {cx : Cx} {e : Expr} {ts : List TStmt}
    (h : lowerS cx (.return_ e) = some ts) :
    ∃ re, lowerE cx e = some re ∧ ts = [.ret (wrapP re 0)] := by
  simp only [lowerS] at h
  cases hle : lowerE cx e with
  | none => simp [hle] at h
  | some re => simp [hle] at h; exact ⟨re, rfl, h.symm⟩

theorem lowerS_if_form {cx : Cx} {c : Expr} {t e : List Stmt} {r : List TStmt}
    (h : lowerS cx (.if_ c t e) = some r) :
    r = [] ∨ ∃ c' t' e', r = [.ifS c' t' e'] := by
  simp only [lowerS] at h
  cases hc : lowerE cx c with
  | none => simp [hc] at h
  | some rc =>
    cases ht : lowerB cx t with
    | none => simp [hc, ht] at h
    | some tt =>
      cases he : lowerB cx e with
      | none => simp [hc, ht, he] at h
      | some ee =>
        simp only [hc, ht, he] at h
        dsimp only [Bind.bind, Option.bind] at h
        split at h
        · split at h
          · cases h; exact Or.inr ⟨_, _, _, rfl⟩
          · split at h
            · cases h; exact Or.inl rfl
            · cases h; exact Or.inr ⟨_, _, _, rfl⟩
        · split at h
          · split at h
            · cases h; exact Or.inl rfl
            · cases h; exact Or.inr ⟨_, _, _, rfl⟩
          · split at h
            · cases h; exact Or.inr ⟨_, _, _, rfl⟩
            · cases h; exact Or.inr ⟨_, _, _, rfl⟩

/-- What the translator makes of an `if`: five shapes. -/
theorem lowerS_if' {cx : Cx} {c : Expr} {t e : List Stmt} {ts : List TStmt}
    (h : lowerS cx (.if_ c t e) = some ts) :
    ∃ rc tt ee, lowerE cx c = some rc ∧ lowerB cx t = some tt ∧ lowerB cx e = some ee ∧
      ((tt = [] ∧ ee = [] ∧ ts = []) ∨
       (tt = [] ∧ ee ≠ [] ∧ ts = [.ifS (.un .not (.paren (wrapP rc 0))) ee .none]) ∨
       (tt ≠ [] ∧ ee = [] ∧ ts = [.ifS (wrapP rc 0) tt .none]) ∨
       (tt ≠ [] ∧ ee ≠ [] ∧ ts = [.ifS (wrapP rc 0) tt (.blk ee)]) ∨
       (∃ c'' t'' e'', ee = [.ifS c'' t'' e''] ∧ ts = [.ifS (wrapP rc 0) tt (.elif c'' t'' e'')])) := by
  simp only [lowerS] at h
  cases hc : lowerE cx c with
  | none => simp [hc] at h
  | some rc =>
    cases ht : lowerB cx t with
    | none => simp [hc, ht] at h
    | some tt =>
      cases he : lowerB cx e with
      | none => simp [hc, ht, he] at h
      | some ee =>
        refine ⟨rc, tt, ee, rfl, rfl, rfl, ?_⟩
        simp only [hc, ht, he] at h
        split at h
        next c1 t1 e1 hshape =>
          dsimp only [Bind.bind, Option.bind] at h
          split at h
          next =>
            cases h
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl⟩)))
          next hne =>
            have hee : ee = [] := by
              have hf := lowerS_if_form (cx := cx) (r := ee)
                (by rw [lowerB_single] at he; exact he)
              rcases hf with hf | ⟨a, b, c2, hf⟩
              · exact hf
              · exact absurd hf (by intro h2; exact hne a b c2 h2)
            subst hee
            by_cases htt : tt.isEmpty = true
            · simp only [htt, ite_true] at h
              cases h
              exact Or.inl ⟨List.isEmpty_iff.mp htt, rfl, rfl⟩
            · simp only [htt, ite_false] at h
              cases h
              exact Or.inr (Or.inr (Or.inl ⟨by simpa using htt, rfl, rfl⟩))
        next hshape =>
          dsimp only [Bind.bind, Option.bind] at h
          by_cases htt : tt.isEmpty = true
          · by_cases hee : ee.isEmpty = true
            · simp only [htt, hee, ite_true] at h
              cases h
              exact Or.inl ⟨List.isEmpty_iff.mp htt, List.isEmpty_iff.mp hee, rfl⟩
            · simp only [htt, hee, ite_true, ite_false] at h
              cases h
              exact Or.inr (Or.inl ⟨List.isEmpty_iff.mp htt, by simpa using hee, rfl⟩)
          · by_cases hee : ee.isEmpty = true
            · simp only [htt, hee, ite_true, ite_false] at h
              cases h
              exact Or.inr (Or.inr (Or.inl ⟨by simpa using htt, List.isEmpty_iff.mp hee, rfl⟩))
            · simp only [htt, hee, ite_false] at h
              cases h
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa using htt, by simpa using hee, rfl⟩)))

/-! ## `if` -/

/-- An `if` of a pure condition, with the branches simulated. -/
theorem sim_if_stmt {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {cx : Cx}
    (hT : cx.types = ty) {c : Expr}
    (hc : Pure ty ok c) {rc : TExpr × Nat} (hlc : lowerE cx c = some rc) {t e : List Stmt}
    {tt : List TStmt} {te : TElse} (hth : ScopedSim ty tp p ok t tt) (hel : ElseSim ty tp p ok e te)
    {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow}
    (hk : CallsOK ty tp p ok d) (hr : REnv ty env tenv)
    (h : runM (execStmtD d env (.if_ c t e)) p s = .ok (fl, s')) :
    ∃ n tfl, execStmt tp n tenv (.ifS (wrapP rc 0) tt te) = some tfl ∧ RFlow ty fl tfl := by
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
  | succ d =>
  obtain ⟨b, s0, s1, hcv, hbr⟩ := ir_if_inv h
  obtain ⟨n1, tv, hev, hrep⟩ := sim_pure (tp := tp) hT hc hlc (hk.mono (Nat.le_succ _)) hr hcv
  obtain ⟨n1', hev'⟩ := evalE_wrap hev rc.2 0
  have hb := hrep.inv_bool
  subst hb
  cases b
  · obtain ⟨n2, tfl, hbo, hrf⟩ := hel (hk.mono (Nat.le_succ _)) hr (by simpa using hbr)
    have hev2 : evalE tp (max n1' n2) tenv (wrapP rc 0) = some (.bool false) :=
      evalE_mono (Nat.le_max_left _ _) hev'
    have hse := execElse_mono (Nat.le_max_right n1' n2) hbo
    exact ⟨max n1' n2 + 1, tfl, by simp [execStmt, hev2, hse], hrf⟩
  · obtain ⟨n2, tfl, hbo, hrf⟩ := hth (hk.mono (Nat.le_succ _)) hr (by simpa using hbr)
    have hev2 : evalE tp (max n1' n2) tenv (wrapP rc 0) = some (.bool true) :=
      evalE_mono (Nat.le_max_left _ _) hev'
    have hse := scopedB_mono (Nat.le_max_right n1' n2) hbo
    exact ⟨max n1' n2 + 1, tfl, by simp [execStmt, hev2, hse], hrf⟩

/-- The negated shape: `if (!(c)) { e }` where the then-branch of the IR lowers to nothing. -/
theorem sim_if_neg {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {cx : Cx}
    (hT : cx.types = ty) {c : Expr}
    (hc : Pure ty ok c) {rc : TExpr × Nat} (hlc : lowerE cx c = some rc) {t e : List Stmt}
    {ee : List TStmt} (hth : ElseSim ty tp p ok t .none) (hel : ScopedSim ty tp p ok e ee)
    {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow}
    (hk : CallsOK ty tp p ok d) (hr : REnv ty env tenv)
    (h : runM (execStmtD d env (.if_ c t e)) p s = .ok (fl, s')) :
    ∃ n tfl, execStmt tp n tenv (.ifS (.un .not (.paren (wrapP rc 0))) ee .none) = some tfl ∧
      RFlow ty fl tfl := by
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
  | succ d =>
  obtain ⟨b, s0, s1, hcv, hbr⟩ := ir_if_inv h
  obtain ⟨n1, tv, hev, hrep⟩ := sim_pure (tp := tp) hT hc hlc (hk.mono (Nat.le_succ _)) hr hcv
  obtain ⟨n1', hev'⟩ := evalE_wrap hev rc.2 0
  have hb := hrep.inv_bool
  subst hb
  cases b
  · obtain ⟨n2, tfl, hbo, hrf⟩ := hel (hk.mono (Nat.le_succ _)) hr (by simpa using hbr)
    have hev2 : evalE tp (max n1' n2 + 2) tenv (.un .not (.paren (wrapP rc 0))) = some (.bool true) := by
      have := evalE_mono (Nat.le_max_left n1' n2) hev'
      simp [evalE, wrapP, this, unOp]
    have hse := scopedB_mono (Nat.le_trans (Nat.le_max_right n1' n2) (Nat.le_add_right _ 2)) hbo
    exact ⟨max n1' n2 + 2 + 1, tfl, by simp [execStmt, hev2, hse], hrf⟩
  · obtain ⟨n2, tfl, hbo, hrf⟩ := hth (hk.mono (Nat.le_succ _)) hr (by simpa using hbr)
    have hev2 : evalE tp (max n1' n2 + 2) tenv (.un .not (.paren (wrapP rc 0))) = some (.bool false) := by
      have := evalE_mono (Nat.le_max_left n1' n2) hev'
      simp [evalE, wrapP, this, unOp]
    have hse := execElse_mono (Nat.le_trans (Nat.le_max_right n1' n2) (Nat.le_add_right _ 2)) hbo
    exact ⟨max n1' n2 + 2 + 1, tfl, by simp [execStmt, hev2, hse], hrf⟩

/-! ## The checker: which statements the proof covers -/

/-- A structure's constructor is named `mk` (see `Rep`), as a check. -/
def structOk (ty : Types) (t : Name) (c : String) : Bool :=
  match ty.get? t with
  | some (.struct ..) => c == "mk"
  | _ => true

theorem structOk_sound {ty : Types} {t : Name} {c : String} (h : structOk ty t c = true) :
    ∀ nm ps fl, ty.get? t = some (.struct nm ps fl) → c = "mk" := by
  intro nm ps fl hg
  have hg' : ty[t]? = some (.struct nm ps fl) := hg
  simp only [structOk, Std.HashMap.get?_eq_getElem?, hg'] at h
  simpa using h

/-- The primitives of `opqOps` whose host model is proved to represent them
(`Correctness/Target/TS/Opq.lean`: `hostGood_proven`); the others are hypotheses. -/
def provenOps : List Prim :=
  [.nat_repr, .int_repr, .int_neg, .nat_max, .nat_min, .string_length, .string_utf8_size,
   .string_singleton, .string_push, .char_of_nat, .char_to_nat, .list_cons, .array_push,
   .char_lt, .char_le, .string_to_list, .list_reverse, .list_head_d,
   .list_range, .string_lt, .string_split_on, .string_get,
   .string_extract, .string_of_list, .string_intercalate,
   .array_get_d, .array_set, .list_append, .list_replicate, .panic_unless, .string_contains,
   .string_is_valid, .string_prev, .option_none, .option_get_d, .option_some,
   .option_is_some, .option_is_none, .list_length, .array_size, .list_is_empty,
   .array_to_list]

/-- A primitive written as an `opq` node whose host model `ok` covers. -/
def opqB (ok : Name → Bool) (op : Prim) : Bool := decide (OpqOp op) && ok (opName op)

theorem opqB_true {ok : Name → Bool} {op : Prim} (h : opqB ok op = true) :
    OpqOp op ∧ ok (opName op) = true := by
  simpa [opqB] using h

mutual
/-- The expressions of `Pure`, as a check (`ok f`: the call of `f` is covered). -/
def pureB (ty : Types) (ok : Name → Bool) : Expr → Bool
  | .var _ => true
  | .lit (.nat _) => true
  | .lit (.str _) => true
  | .lit (.bool _) => true
  | .lit (.char _) => true
  | .lit .unit => true
  | .lit _ => false
  | .prim op [a, b] => ((binOf op).isSome || (rtOf op).isSome || isAndOr op || isProdMk op || opqB ok op) && pureB ty ok a && pureB ty ok b
  | .prim op [a] => (isPrim1 op || opqB ok op) && pureB ty ok a
  | .prim .array_empty [] => true
  | .prim op as => opqB ok op && pureEs ty ok as
  | .field e _ => pureB ty ok e
  | .construct t c fs => structOk ty t c &&
    fs.all (fun q => Leanto.Backend.TS.Check.fieldKind ty q.1 == .any) && pureFs ty ok fs
  | .call f as => ok f && pureEs ty ok as
  | .apply .. => false
  | .lambda .. => false
def pureEs (ty : Types) (ok : Name → Bool) : List Expr → Bool
  | [] => true
  | e :: es => pureB ty ok e && pureEs ty ok es
def pureFs (ty : Types) (ok : Name → Bool) : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: es => pureB ty ok e && pureFs ty ok es
end

/-- `Pure` of every expression of a list. -/
def PureAll (P : Expr → Prop) : List Expr → Prop
  | [] => True
  | e :: es => P e ∧ PureAll P es

def PureAllF (P : Expr → Prop) : List (String × Expr) → Prop
  | [] => True
  | (_, e) :: es => P e ∧ PureAllF P es

theorem PureAll.mem {P : Expr → Prop} : ∀ {es : List Expr}, PureAll P es → ∀ a ∈ es, P a
  | [], _, a, ha => by simp at ha
  | e :: es, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact PureAll.mem h.2 a ha

theorem PureAllF.mem {P : Expr → Prop} : ∀ {fs : List (String × Expr)}, PureAllF P fs →
    ∀ q ∈ fs, P q.2
  | [], _, q, hq => by simp at hq
  | (n, e) :: fs, h, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact PureAllF.mem h.2 q hq

mutual
theorem pureB_sound (ty : Types) (ok : Name → Bool) : ∀ e : Expr, pureB ty ok e = true →
    Pure ty (fun f => ok f = true) e
  | .var n, _ => .var n
  | .lit (.nat n), _ => .nat n
  | .lit (.str s), _ => .str s
  | .lit (.bool b), _ => .bool b
  | .lit (.char c), _ => .char c
  | .lit .unit, _ => .unit
  | .lit (.sint _ _), h => by simp [pureB] at h
  | .lit (.float _), h => by simp [pureB] at h
  | .prim op [], h => by
    by_cases ho : opqB ok op = true
    · exact Pure.opq (opqB_true ho).1 (opqB_true ho).2 (by simp)
    · have ho' : opqB ok op = false := by simpa using ho
      cases op <;> simp [pureB, ho'] at h ⊢
      exact Pure.nil0 rfl
  | .prim op [a], h => by
    simp only [pureB, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1 with h1 | h1
    · have h5 : Prim1 op := by cases op <;> simp [isPrim1] at h1 <;> first | exact .not | exact .ofNat | exact .fst | exact .snd | exact .toNat | exact .natAbs | exact .eok | exact .eerr
      exact Pure.un1 h5 (pureB_sound ty ok a h.2)
    · refine Pure.opq (opqB_true h1).1 (opqB_true h1).2 ?_
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact pureB_sound ty ok x h.2
  | .prim op [a, b], h => by
    simp only [pureB, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    by_cases ho : opqB ok op = true
    · refine Pure.opq (opqB_true ho).1 (opqB_true ho).2 ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact pureB_sound ty ok x h2
      · exact pureB_sound ty ok x h3
    have ho' : opqB ok op = false := by simpa using ho
    simp only [ho', Bool.or_false] at h1
    cases hb : binOf op with
    | some o => exact Pure.prim hb (pureB_sound ty ok a h2) (pureB_sound ty ok b h3)
    | none =>
      cases hr : rtOf op with
      | some f => exact Pure.rt2 hr (pureB_sound ty ok a h2) (pureB_sound ty ok b h3)
      | none =>
        rw [hb, hr] at h1
        by_cases h4 : isAndOr op = true
        · have h5 : op = .bool_and ∨ op = .bool_or := by
            cases op <;> simp [isAndOr] at h4 <;> simp
          exact Pure.andOr h5 (pureB_sound ty ok a h2) (pureB_sound ty ok b h3)
        · have h6 : isProdMk op = true := by simpa [h4] using h1
          have h7 : op = .prod_mk := by cases op <;> simp [isProdMk] at h6 <;> rfl
          subst h7
          exact Pure.prodMk (pureB_sound ty ok a h2) (pureB_sound ty ok b h3)
  | .prim op (a :: b :: c :: rest), h => by
    simp only [pureB, Bool.and_eq_true] at h
    exact Pure.opq (opqB_true h.1).1 (opqB_true h.1).2
      (PureAll.mem (pureEs_sound ty ok _ h.2))
  | .field e f, h => Pure.field e f (pureB_sound ty ok e (by simpa [pureB] using h))
  | .construct t c fs, h => by
    simp only [pureB, Bool.and_eq_true] at h
    obtain ⟨⟨h1, hk⟩, h2⟩ := h
    refine Pure.construct t c fs (structOk_sound h1) (fun q hq => ?_) (PureAllF.mem (pureFs_sound ty ok fs h2))
    simpa using List.all_eq_true.mp hk q hq
  | .call f as, h => by
    simp only [pureB, Bool.and_eq_true] at h
    exact Pure.call f as h.1 (PureAll.mem (pureEs_sound ty ok as h.2))
  | .apply .., h => by simp [pureB] at h
  | .lambda .., h => by simp [pureB] at h
theorem pureEs_sound (ty : Types) (ok : Name → Bool) : ∀ es : List Expr, pureEs ty ok es = true →
    PureAll (Pure ty (fun f => ok f = true)) es
  | [], _ => trivial
  | e :: es, h => by
    simp only [pureEs, Bool.and_eq_true] at h
    exact ⟨pureB_sound ty ok e h.1, pureEs_sound ty ok es h.2⟩
theorem pureFs_sound (ty : Types) (ok : Name → Bool) : ∀ fs : List (String × Expr), pureFs ty ok fs = true →
    PureAllF (Pure ty (fun f => ok f = true)) fs
  | [], _ => trivial
  | (n, e) :: fs, h => by
    simp only [pureFs, Bool.and_eq_true] at h
    exact ⟨pureB_sound ty ok e h.1, pureFs_sound ty ok fs h.2⟩
end


/-! ## Scopes: an `if`'s flow is already trimmed -/

theorem drop_drop_self {α : Type} (l : List α) (k : Nat) :
    (l.drop (l.length - k)).drop ((l.drop (l.length - k)).length - k) = l.drop (l.length - k) := by
  have : (l.drop (l.length - k)).length - k = 0 := by
    rw [List.length_drop]; omega
  rw [this]; rfl

theorem trimT_idem (env : Env) (fl : Flow) : trimT env (trimT env fl) = trimT env fl := by
  cases fl <;> simp only [trimT, drop_drop_self]

theorem trimT_self (env : Env) : trimT env (.next env) = .next env := by
  simp [trimT]

theorem scopedB_trim {tp : TProg} {n : Nat} {env : Env} {b : List TStmt} {fl : Flow}
    (h : scopedB tp n env env b = some fl) : trimT env fl = fl := by
  cases n with
  | zero => simp [scopedB] at h
  | succ n =>
    simp only [scopedB] at h
    cases hb : execBlock tp n env b with
    | none => rw [hb] at h; simp at h
    | some x =>
      rw [hb] at h
      cases x <;> simp at h <;> subst h <;> simp only [trimT, drop_drop_self]

theorem execElse_trim {tp : TProg} : ∀ (e : TElse) {n : Nat} {env : Env} {fl : Flow},
    execElse tp n env e = some fl → trimT env fl = fl
  | .none, n, env, fl, h => by
    cases n with
    | zero => simp [execElse] at h
    | succ n => simp only [execElse] at h; cases h; exact trimT_self env
  | .blk b, n, env, fl, h => by
    cases n with
    | zero => simp [execElse] at h
    | succ n => exact scopedB_trim (by simpa [execElse] using h)
  | .elif c t e, n, env, fl, h => by
    cases n with
    | zero => simp [execElse] at h
    | succ n =>
      simp only [execElse] at h
      cases hc : evalE tp n env c with
      | none => rw [hc] at h; simp at h
      | some v =>
        rw [hc] at h
        cases v <;> simp at h
        rename_i b
        cases b
        · exact execElse_trim e (by simpa using h)
        · exact scopedB_trim (by simpa using h)

theorem execStmt_ifS_trim {tp : TProg} {n : Nat} {env : Env} {c : TExpr} {t : List TStmt} {e : TElse}
    {fl : Flow} (h : execStmt tp n env (.ifS c t e) = some fl) : trimT env fl = fl := by
  cases n with
  | zero => simp [execStmt] at h
  | succ n =>
    simp only [execStmt] at h
    cases hc : evalE tp n env c with
    | none => rw [hc] at h; simp at h
    | some v =>
      rw [hc] at h
      cases v <;> simp at h
      rename_i b
      cases b
      · exact execElse_trim e (by simpa using h)
      · exact scopedB_trim (by simpa using h)

section sims2
variable {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop}

/-- A block of the IR whose tree is one `if` (an `else if`): the `elif` of the tree. -/
theorem BlockSim.elif {e : List Stmt} {c : TExpr} {t : List TStmt} {e' : TElse}
    (h : BlockSim ty tp p ok e [.ifS c t e']) : ElseSim ty tp p ok e (.elif c t e') := by
  intro d env tenv s s' fl hk hr hrun
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [scopedBlockD, depthExhausted] using hrun)).elim
  | succ d =>
    obtain ⟨fl0, h1, rfl⟩ := scopedBlock_inv hrun
    obtain ⟨n, tfl, hb, hrf⟩ := h (hk.mono (Nat.le_succ _)) hr h1
    cases n with
    | zero => simp [execBlock] at hb
    | succ n =>
      rw [execBlock_single] at hb
      have htr := execStmt_ifS_trim hb
      have hrf' := rflow_trim hr hrf
      rw [htr] at hrf'
      cases n with
      | zero => simp [execStmt] at hb
      | succ k =>
        refine ⟨k + 1, tfl, ?_, hrf'⟩
        simpa [execStmt, execElse] using hb

theorem scopedB_nil {n : Nat} {tenv : Env} {tfl : Flow}
    (h : scopedB tp n tenv tenv [] = some tfl) : tfl = .next tenv := by
  cases n with
  | zero => simp [scopedB] at h
  | succ n =>
    simp only [scopedB, execBlock_nil] at h
    cases h
    simp

theorem BlockSim.nil_flow {b : List Stmt} (h : BlockSim ty tp p ok b []) {d : Nat}
    {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow}
    (hk : CallsOK ty tp p ok d) (hr : REnv ty env tenv)
    (hrun : runM (scopedBlockD d env env b) p s = .ok (fl, s')) : RFlow ty fl (.next tenv) := by
  obtain ⟨n, tfl, hb, hrf⟩ := h.scoped hk hr hrun
  have := scopedB_nil hb
  subst this
  exact hrf

end sims2

end Correctness.Target.TS
