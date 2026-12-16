import Correctness.Target.TS.Match

/-!
# Link 3, TypeScript: declarations, mutable variables, `continue`, loops (proofs-0.8)

The statements that do not end a block with a value: `declare`, `var_`, `continue_`, `assign`
and `loop`, each simulated by what the translator writes (`letD`, `letI`, `cont`, `assign` or
`assignMany`, `loop`).
-/

namespace Correctness.Target.TS

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Lower
open Lean (Name)

theorem lowerS_declare {cx : Cx} {n : String} {t : Ty} {ts : List TStmt}
    (h : lowerS cx (.declare n t) = some ts) : ts = [.letD n t] := by
  simp only [lowerS] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem lowerS_continue {cx : Cx} {ts : List TStmt}
    (h : lowerS cx .continue_ = some ts) : ts = [.cont] := by
  simp only [lowerS] at h
  exact (Option.some.inj h).symm

theorem lowerS_var {cx : Cx} {n : String} {t : Ty} {e : Expr} {ts : List TStmt}
    (h : lowerS cx (.var_ n t e) = some ts) :
    Ty.safe t = true ∧ ∃ re, lowerE cx e = some re ∧ ts = [.letI n t (wrapP re 1)] := by
  simp only [lowerS] at h
  by_cases hc : (!Ty.safe t || !cx.muts.contains n) = true
  · rw [if_pos hc] at h; cases h
  · have hc' : (!Ty.safe t || !cx.muts.contains n) = false := by simpa using hc
    rw [if_neg hc] at h
    have hsafe : Ty.safe t = true := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hc'; exact hc'.1
    refine ⟨hsafe, ?_⟩
    cases hle : lowerE cx e with
    | none => simp [hle] at h
    | some re =>
      simp only [hle, Option.bind_some] at h
      exact ⟨re, rfl, (Option.some.inj h).symm⟩

theorem sim_declare {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {n : String} {t : Ty} :
    StmtSim ty tp p ok (.declare n t) [.letD n t] := by
  refine StmtSim.single ?_
  intro d env tenv s s' fl hk hr h
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
  | succ d =>
    simp only [execStmtD] at h
    obtain ⟨u, s0, htick, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h2
    exact ⟨1, _, rfl, RFlow.next (REnv.cons Rep.undef hr)⟩

theorem sim_continue {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} :
    StmtSim ty tp p ok .continue_ [.cont] := by
  refine StmtSim.single ?_
  intro d env tenv s s' fl hk hr h
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
  | succ d =>
    simp only [execStmtD] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    exact ⟨1, _, rfl, RFlow.cont hr⟩

theorem sim_loop_run {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {body : List Stmt}
    {tb : List TStmt} (hs : ScopedSim ty tp p ok body tb) :
    ∀ (d : Nat) {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow},
      CallsOK ty tp p ok d → REnv ty env tenv →
      runM (runLoopD d env body) p s = .ok (fl, s') →
      ∃ n tfl, runLoop tp n tenv tb = some tfl ∧ RFlow ty fl tfl
  | 0, env, tenv, s, s', fl, hk, hr, h =>
    (runM_failWith_ne (by simpa [runLoopD, depthExhausted] using h)).elim
  | d + 1, env, tenv, s, s', fl, hk, hr, h => by
    simp only [runLoopD] at h
    obtain ⟨u, s0, htick, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨fl0, s1, hb, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨n1, tfl0, hsc, hrf⟩ := hs (hk.mono (Nat.le_succ _)) hr hb
    cases fl0 with
    | ret v =>
      obtain ⟨rfl, rfl⟩ := runM_pure_ok h3
      cases hrf with
      | ret hv => exact ⟨n1 + 1, _, by simp [runLoop, hsc], RFlow.ret hv⟩
    | next e =>
      cases hrf with
      | next hre =>
        obtain ⟨n2, tfl, hl, hrf2⟩ := sim_loop_run hs d (hk.mono (Nat.le_succ _)) hre h3
        refine ⟨max n1 n2 + 1, tfl, ?_, hrf2⟩
        have a1 := scopedB_mono (Nat.le_max_left n1 n2) hsc
        have a2 := runLoop_mono (Nat.le_max_right n1 n2) hl
        simp [runLoop, a1, a2]
    | cont e =>
      cases hrf with
      | cont hre =>
        obtain ⟨n2, tfl, hl, hrf2⟩ := sim_loop_run hs d (hk.mono (Nat.le_succ _)) hre h3
        refine ⟨max n1 n2 + 1, tfl, ?_, hrf2⟩
        have a1 := scopedB_mono (Nat.le_max_left n1 n2) hsc
        have a2 := runLoop_mono (Nat.le_max_right n1 n2) hl
        simp [runLoop, a1, a2]

theorem sim_loop {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {body : List Stmt}
    {tb : List TStmt} (hs : ScopedSim ty tp p ok body tb) :
    StmtSim ty tp p ok (.loop body) [.loop tb] := by
  refine StmtSim.single ?_
  intro d env tenv s s' fl hk hr h
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
  | succ d =>
    simp only [execStmtD] at h
    obtain ⟨n, tfl, hl, hrf⟩ := sim_loop_run hs d (hk.mono (Nat.le_succ _)) hr h
    exact ⟨n + 1, tfl, by simp [execStmt, hl], hrf⟩

theorem lowerS_loop {cx : Cx} {b : List Stmt} {ts : List TStmt}
    (h : lowerS cx (.loop b) = some ts) : ∃ tb, lowerB cx b = some tb ∧ ts = [.loop tb] := by
  simp only [lowerS] at h
  cases hb : lowerB cx b with
  | none => simp [hb] at h
  | some tb => simp [hb] at h; exact ⟨tb, rfl, h.symm⟩

/-! ## `var_` -/

theorem ir_varS_inv {d : Nat} {env : Eval.Env} {n : String} {t : Ty} {e : Expr} {p : Program}
    {s s' : EvalState} {fl : Eval.Flow}
    (h : runM (execStmtD (d + 1) env (.var_ n t e)) p s = .ok (fl, s')) :
    ∃ v s0 s1, runM (evalExprD d env e) p s0 = .ok (v, s1) ∧
      fl = .next ((n, Eval.coerce t v) :: env) := by
  simp only [execStmtD] at h
  obtain ⟨u, s0, htick, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨v, s1, hv, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
  have h4 : runM (pure (Eval.Flow.next ((n, Eval.coerce t v) :: env)) : EvalM Eval.Flow) p s1 = .ok (fl, s') := h3
  obtain ⟨rfl, rfl⟩ := runM_pure_ok h4
  exact ⟨v, s0, _, hv, rfl⟩

theorem sim_var {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {cx : Cx}
    (hT : cx.types = ty) {n : String} {t : Ty} {e : Expr} {ts : List TStmt}
    (he : Pure ty ok e) (hl : lowerS cx (.var_ n t e) = some ts) :
    StmtSim ty tp p ok (.var_ n t e) ts := by
  obtain ⟨hsafe, re, hle, rfl⟩ := lowerS_var hl
  refine StmtSim.single ?_
  intro d env tenv s s' fl hk hr h
  cases d with
  | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
  | succ d =>
    obtain ⟨v, s0, s2, hv, rfl⟩ := ir_varS_inv h
    obtain ⟨n1, tv, hen, hrv⟩ := sim_pure (tp := tp) hT he hle (hk.mono (Nat.le_succ _)) hr hv
    obtain ⟨n2, hx2⟩ := evalE_wrap hen re.2 1
    exact ⟨n2 + 1, _, by simp [execStmt, wrapP, hx2],
      RFlow.next (REnv.cons (Rep.coerce hsafe hrv) hr)⟩

/-! ## `assign` -/

theorem renv_any {ty : Types} {env : Eval.Env} {tenv : Env} (h : REnv ty env tenv) (n : String) :
    env.any (·.1 == n) = tenv.any (·.1 == n) := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [List.any_cons, ih]

theorem renv_go {ty : Types} {n : String} {v : Val} {tv : TVal} (hv : Rep ty v tv) :
    ∀ {env : Eval.Env} {tenv : Env}, REnv ty env tenv →
      REnv ty (assignVar.go n v env) (setVar.go n tv tenv) := by
  intro env tenv h
  induction h with
  | nil => exact REnv.nil
  | @cons k w tw e te hw hrest ih =>
    simp only [assignVar.go, setVar.go]
    by_cases hk : (k == n) = true
    · simp only [hk, if_true]; exact REnv.cons hv hrest
    · simp only [hk, Bool.false_eq_true, if_false]; exact REnv.cons hw ih

theorem assign_step {ty : Types} {p : Program} {s s' : EvalState} {env env1 : Eval.Env} {tenv : Env}
    {n : String} {v : Val} {tv : TVal} (hr : REnv ty env tenv) (hv : Rep ty v tv)
    (h : runM (assignVar env n v) p s = .ok (env1, s')) :
    ∃ tenv1, setVar tenv n tv = some tenv1 ∧ REnv ty env1 tenv1 := by
  simp only [assignVar] at h
  by_cases hc : (!env.any (·.1 == n)) = true
  · rw [if_pos hc] at h
    obtain ⟨u, s1, h1, -⟩ := runM_bind_inv _ _ _ _ _ _ h
    exact (runM_failWith_ne h1).elim
  · rw [if_neg hc] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    have hany : env.any (·.1 == n) = true := by simpa using hc
    rw [renv_any hr] at hany
    refine ⟨setVar.go n tv tenv, ?_, renv_go hv hr⟩
    simp [setVar, hany]

theorem assign_fold {ty : Types} {p : Program} :
    ∀ (vs : List (String × Val)) (tvs : List TVal) {env env' : Eval.Env} {tenv : Env}
      {s s' : EvalState}, RepL ty (vs.map (·.2)) tvs → REnv ty env tenv →
      runM (vs.foldlM (fun env (q : String × Val) => assignVar env q.1 q.2) env) p s = .ok (env', s') →
      ∃ tenv', ((vs.map (·.1)).zip tvs).foldlM (fun env (q : String × TVal) => setVar env q.1 q.2) tenv =
        some tenv' ∧ REnv ty env' tenv'
  | [], tvs, env, env', tenv, s, s', hv, hr, h => by
    simp only [List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    simp only [List.map_nil] at hv
    cases hv
    exact ⟨tenv, by simp, hr⟩
  | (n, v) :: vs, tvs, env, env', tenv, s, s', hv, hr, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨env1, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    simp only [List.map_cons] at hv
    cases hv with
    | cons hv1 hvs =>
      obtain ⟨tenv1, hset, hr1⟩ := assign_step hr hv1 h1
      obtain ⟨tenv', hrest, hr'⟩ := assign_fold vs _ hvs hr1 h2
      refine ⟨tenv', ?_, hr'⟩
      simp only [List.map_cons, List.zip_cons_cons, List.foldlM_cons, hset]
      exact hrest

theorem RepF.vals {ty : Types} : ∀ {vs : List (String × Val)} {tfs : List (String × TVal)},
    RepF ty vs tfs → RepL ty (vs.map (·.2)) (tfs.map (·.2))
  | _, _, .nil => RepL.nil
  | _, _, .cons _ hv _ _ hr => RepL.cons hv (RepF.vals hr)

theorem evalProps_vals {tp : TProg} : ∀ {n : Nat} {env : Env} {ps : List (String × TExpr)}
    {tfs : List (String × TVal)}, evalProps tp n env ps = some tfs →
    evalEs tp n env (ps.map (·.2)) = some (tfs.map (·.2))
  | 0, env, ps, tfs, h => by simp [evalProps] at h
  | n + 1, env, [], tfs, h => by
    simp only [evalProps, Option.some.injEq] at h
    subst h; simp [evalEs]
  | n + 1, env, (m, e) :: ps, tfs, h => by
    simp only [evalProps] at h
    cases he : evalE tp n env e with
    | none => simp [he] at h
    | some v =>
      cases hp : evalProps tp n env ps with
      | none => simp [he, hp] at h
      | some vs =>
        simp only [he, hp, Option.bind_some] at h
        have h' := Option.some.inj h
        subst h'
        have := evalProps_vals hp
        simp [evalEs, he, this]

theorem fields_names {cx : Cx} : ∀ {ts : List (String × Expr)} {ps : List (String × TExpr)},
    lowerFields cx ts = some ps → ps.map (·.1) = ts.map (·.1)
  | [], ps, h => by simp only [lowerFields, Option.some.injEq] at h; subst h; rfl
  | (n, e) :: ts, ps, h => by
    obtain ⟨-, x, xs, -, hxs, rfl⟩ := lowerFields_cons h
    simp [fields_names hxs]

theorem lowerS_assign {cx : Cx} {ts : List (String × Expr)} {r : List TStmt}
    (h : lowerS cx (.assign ts) = some r) :
    ∃ ps, lowerFields cx ts = some ps ∧
      ((∃ n v, ps = [(n, v)] ∧ r = [.assign n v]) ∨
        r = [.assignMany (ps.map (·.1)) (ps.map (·.2))]) := by
  simp only [lowerS] at h
  by_cases hc : (!(ts.all fun (q : String × Expr) => cx.muts.contains q.1)) = true
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h
    cases hps : lowerFields cx ts with
    | none => simp [hps] at h
    | some ps =>
      simp only [hps, Option.bind_some] at h
      refine ⟨ps, rfl, ?_⟩
      rcases ps with _ | ⟨⟨n, v⟩, _ | ⟨q2, rest⟩⟩
      · right; simpa using h.symm
      · left; exact ⟨n, v, rfl, by simpa using h.symm⟩
      · right; simpa using h.symm

theorem ir_assign_inv {d : Nat} {env : Eval.Env} {ts : List (String × Expr)} {p : Program}
    {s s' : EvalState} {fl : Eval.Flow}
    (h : runM (execStmtD (d + 1) env (.assign ts)) p s = .ok (fl, s')) :
    ∃ vs env' s0 s1, runM (ts.mapM fun q => do pure (q.1, ← evalExprD d env q.2) :
        EvalM (List (String × Val))) p s0 = .ok (vs, s1) ∧
      runM (vs.foldlM (fun env (q : String × Val) => assignVar env q.1 q.2) env) p s1 = .ok (env', s') ∧
      fl = .next env' := by
  simp only [execStmtD] at h
  obtain ⟨u, s0, htick, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨vs, s1, hvs, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨env', s2, hf, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨rfl, rfl⟩ := runM_pure_ok h4
  exact ⟨vs, env', s0, s1, hvs, hf, rfl⟩

theorem mapM_fst {p : Program} {d : Nat} {env : Eval.Env} :
    ∀ (ts : List (String × Expr)) {s s' : EvalState} {vs : List (String × Val)},
      runM (ts.mapM fun q => do pure (q.1, ← evalExprD d env q.2) :
        EvalM (List (String × Val))) p s = .ok (vs, s') → vs.map (·.1) = ts.map (·.1)
  | [], s, s', vs, h => by
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h
    rfl
  | q :: ts, s, s', vs, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨a, s1, ha, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨v, s2, hv, ha'⟩ := runM_bind_inv _ _ _ _ _ _ ha
    obtain ⟨rfl, rfl⟩ := runM_pure_ok ha'
    obtain ⟨rest, s3, hrest, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := runM_pure_ok h3
    simp [mapM_fst ts hrest]

theorem evalEs_single {tp : TProg} {m : Nat} {env : Env} {e : TExpr} {t : TVal}
    (h : evalEs tp m env [e] = some [t]) : ∃ k, evalE tp k env e = some t := by
  cases m with
  | zero => simp [evalEs] at h
  | succ k =>
    simp only [evalEs] at h
    cases he : evalE tp k env e with
    | none => simp [he] at h
    | some v =>
      refine ⟨k, ?_⟩
      cases k <;> simp [he, evalEs] at h ⊢ <;> simp_all

theorem assign_pre {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {cx : Cx}
    (hT : cx.types = ty) {ts : List (String × Expr)} {ps : List (String × TExpr)}
    (he : ∀ q ∈ ts, Pure ty ok q.2) (hps : lowerFields cx ts = some ps)
    {d : Nat} {env : Eval.Env} {tenv : Env} {s s' : EvalState} {fl : Eval.Flow}
    (hk : CallsOK ty tp p ok (d + 1)) (hr : REnv ty env tenv)
    (h : runM (execStmtD (d + 1) env (.assign ts)) p s = .ok (fl, s')) :
    ∃ n1 tvs env' tenv', evalEs tp n1 tenv (ps.map (·.2)) = some tvs ∧
      (ps.map (·.1)).length = tvs.length ∧
      ((ps.map (·.1)).zip tvs).foldlM (fun env (q : String × TVal) => setVar env q.1 q.2) tenv =
        some tenv' ∧ REnv ty env' tenv' ∧ fl = .next env' := by
  obtain ⟨vs, env', s0, s1, hmap, hfold, rfl⟩ := ir_assign_inv h
  obtain ⟨n1, tfs, hprops, hrf, -⟩ := sim_fields ts (fun q hq => sim_pure hT (he q hq)) hps
    (hk.mono (Nat.le_succ _)) hr hmap
  have hnames : vs.map (·.1) = ps.map (·.1) := by
    rw [mapM_fst ts hmap, fields_names hps]
  have hvals := RepFV.vals hrf
  obtain ⟨tenv', hfold', hr'⟩ := assign_fold vs _ hvals hr hfold
  rw [hnames] at hfold'
  refine ⟨n1, _, env', tenv', evalProps_vals hprops, ?_, hfold', hr', rfl⟩
  rw [← hnames]
  simpa using hvals.length_eq

theorem sim_assign {ty : Types} {tp : TProg} {p : Program} {ok : Name → Prop} {cx : Cx}
    (hT : cx.types = ty) {ts : List (String × Expr)} {r : List TStmt}
    (he : ∀ q ∈ ts, Pure ty ok q.2) (hl : lowerS cx (.assign ts) = some r) :
    StmtSim ty tp p ok (.assign ts) r := by
  obtain ⟨ps, hps, hshape⟩ := lowerS_assign hl
  rcases hshape with ⟨n, v, rfl, rfl⟩ | rfl
  · refine StmtSim.single ?_
    intro d env tenv s s' fl hk hr h
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
    | succ d =>
      obtain ⟨n1, tvs, env', tenv', hes, hlen, hfold, hr', rfl⟩ := assign_pre hT he hps hk hr h
      simp only [List.map_cons, List.map_nil] at hes hlen hfold
      cases tvs with
      | nil => simp at hlen
      | cons t rest =>
        cases rest with
        | cons _ _ => simp at hlen
        | nil =>
          obtain ⟨k, hk1⟩ := evalEs_single hes
          simp only [List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil] at hfold
          cases hset : setVar tenv n t with
          | none => simp [hset] at hfold
          | some t1 =>
            simp only [hset, Option.bind_some] at hfold
            have hfold' : t1 = tenv' := Option.some.inj hfold
            subst hfold'
            exact ⟨k + 1, _, by simp [execStmt, hk1, hset], RFlow.next hr'⟩
  · refine StmtSim.single ?_
    intro d env tenv s s' fl hk hr h
    cases d with
    | zero => exact (runM_failWith_ne (by simpa [execStmtD, depthExhausted] using h)).elim
    | succ d =>
      obtain ⟨n1, tvs, env', tenv', hes, hlen, hfold, hr', rfl⟩ := assign_pre hT he hps hk hr h
      refine ⟨n1 + 1, _, ?_, RFlow.next hr'⟩
      simp only [execStmt, hes, Option.bind_some]
      simp [hlen, hfold]

end Correctness.Target.TS
