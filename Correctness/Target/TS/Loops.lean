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

end Correctness.Target.TS
