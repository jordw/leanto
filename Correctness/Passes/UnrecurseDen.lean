import Correctness.Passes.UnrecurseExec

/-!
# Unrecurse: a derivation is a run of the evaluator

`ex_den`: what `Ex` derives, the evaluator computes (`Den`): an expression's value with the
state unchanged, a statement's flow spending a fixed fuel, from every state with enough
fuel, in every program of the layouts, at every large enough depth.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-! ## Expressions -/

theorem den_field (lay : Layouts) (E : Env) (e : Expr) (f : String) (v w : Val)
    (h : PE lay E e v) (hf : fieldOf v f = pure w) : PE lay E (.field e f) w := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D + 1, fun d hd q s hq => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have e' : evalExprD (d' + 1) E (.field e f) = (evalExprD d' E e >>= fun v => fieldOf v f) := rfl
  rw [e', runM_bind_ok _ _ q s v s (hD d' (by omega) q s hq), hf]
  rfl

theorem den_PEF_nil (lay : Layouts) (E : Env) : PEF lay E [] [] :=
  ⟨0, fun d _ q s _ => by rw [List.mapM_nil]; rfl⟩

theorem den_PEF_cons (lay : Layouts) (E : Env) (n : String) (a : Expr) (as : List (String × Expr))
    (x : Val) (xs : List (String × Val)) (hx : PE lay E a x) (hxs : PEF lay E as xs) :
    PEF lay E ((n, a) :: as) ((n, x) :: xs) := by
  obtain ⟨D1, h1⟩ := hx
  obtain ⟨D2, h2⟩ := hxs
  refine ⟨max D1 D2, fun d hd q s hq => ?_⟩
  have ha : runM (evPair d E (n, a)) q s = .ok ((n, x), s) := by
    have : evPair d E (n, a) = (evalExprD d E a >>= fun y => pure (n, y)) := rfl
    rw [this, runM_bind_ok _ _ q s x s (h1 d (Nat.le_trans (Nat.le_max_left _ _) hd) q s hq)]
    rfl
  exact runM_mapM_cons_ok _ (n, a) as q s s s (n, x) xs ha
    (h2 d (Nat.le_trans (Nat.le_max_right _ _) hd) q s hq)

theorem den_construct (lay : Layouts) (E : Env) (ty : Lean.Name) (c : String)
    (as : List (String × Expr)) (vs : List (String × Val)) (h : PEF lay E as vs) :
    PE lay E (.construct ty c as) (.rec_ ty c vs) := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D + 1, fun d hd q s hq => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have e' : evalExprD (d' + 1) E (.construct ty c as) =
      (as.mapM (evPair d' E) >>= fun fs => pure (Val.rec_ ty c fs)) := rfl
  rw [e', runM_bind_ok _ _ q s vs s (hD d' (by omega) q s hq)]
  rfl

theorem den_prim (lay : Layouts) (E : Env) (op : Prim) (as : List Expr) (xs : List Val) (x : Val)
    (hst : Strict op as) (hargs : PEL lay E as xs) (hv : PrimV lay op xs x) :
    PE lay E (.prim op as) x :=
  PE_prim_op lay E op as xs x hargs hst ⟨0, fun d _ q s hq => hv (applyValD d) q s hq⟩

theorem den_and_t (lay : Layouts) (E : Env) (a b : Expr) (v : Bool)
    (ha : PE lay E a (.bool true)) (hb : PE lay E b (.bool v)) :
    PE lay E (.prim .bool_and [a, b]) (.bool v) := by
  obtain ⟨D1, h1⟩ := ha
  obtain ⟨D2, h2⟩ := hb
  refine ⟨max D1 D2 + 1, fun d hd q s hq => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have e' : evalExprD (d' + 1) E (.prim .bool_and [a, b]) = (do
      if (← boolOf (← evalExprD d' E a)) then
        pure (.bool (← boolOf (← evalExprD d' E b)))
      else pure (.bool false)) := rfl
  rw [e', runM_bind_ok _ _ q s _ s (h1 d' (by omega) q s hq),
    runM_bind_ok _ _ q s true s rfl]
  simp only [ite_true]
  rw [runM_bind_ok _ _ q s _ s (h2 d' (by omega) q s hq), runM_bind_ok _ _ q s v s rfl]
  rfl

theorem den_and_f (lay : Layouts) (E : Env) (a b : Expr)
    (ha : PE lay E a (.bool false)) :
    PE lay E (.prim .bool_and [a, b]) (.bool false) := by
  obtain ⟨D1, h1⟩ := ha
  refine ⟨D1 + 1, fun d hd q s hq => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have e' : evalExprD (d' + 1) E (.prim .bool_and [a, b]) = (do
      if (← boolOf (← evalExprD d' E a)) then
        pure (.bool (← boolOf (← evalExprD d' E b)))
      else pure (.bool false)) := rfl
  rw [e', runM_bind_ok _ _ q s _ s (h1 d' (by omega) q s hq),
    runM_bind_ok _ _ q s false s rfl]
  rfl

theorem den_or_t (lay : Layouts) (E : Env) (a b : Expr)
    (ha : PE lay E a (.bool true)) :
    PE lay E (.prim .bool_or [a, b]) (.bool true) := by
  obtain ⟨D1, h1⟩ := ha
  refine ⟨D1 + 1, fun d hd q s hq => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have e' : evalExprD (d' + 1) E (.prim .bool_or [a, b]) = (do
      if (← boolOf (← evalExprD d' E a)) then pure (.bool true)
      else pure (.bool (← boolOf (← evalExprD d' E b)))) := rfl
  rw [e', runM_bind_ok _ _ q s _ s (h1 d' (by omega) q s hq),
    runM_bind_ok _ _ q s true s rfl]
  rfl

theorem den_or_f (lay : Layouts) (E : Env) (a b : Expr) (v : Bool)
    (ha : PE lay E a (.bool false)) (hb : PE lay E b (.bool v)) :
    PE lay E (.prim .bool_or [a, b]) (.bool v) := by
  obtain ⟨D1, h1⟩ := ha
  obtain ⟨D2, h2⟩ := hb
  refine ⟨max D1 D2 + 1, fun d hd q s hq => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have e' : evalExprD (d' + 1) E (.prim .bool_or [a, b]) = (do
      if (← boolOf (← evalExprD d' E a)) then pure (.bool true)
      else pure (.bool (← boolOf (← evalExprD d' E b)))) := rfl
  rw [e', runM_bind_ok _ _ q s _ s (h1 d' (by omega) q s hq),
    runM_bind_ok _ _ q s false s rfl]
  simp only [Bool.false_eq_true, ite_false]
  rw [runM_bind_ok _ _ q s _ s (h2 d' (by omega) q s hq), runM_bind_ok _ _ q s v s rfl]
  rfl

/-! ## Statements -/

theorem den_runs_declare (lay : Layouts) (E : Env) (n : String) (t : Ty) :
    Runs lay (fun d => execStmtD d E (.declare n t)) 1 (.next ((n, .undef) :: E)) := by
  refine ⟨1, fun d hd q s0 u hq hu => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have e' : execStmtD (d' + 1) E (.declare n t) =
      (tick >>= fun _ => pure (Flow.next ((n, .undef) :: E))) := rfl
  show runM (execStmtD (d' + 1) E (.declare n t)) q (wf s0 u) = _
  rw [e', runM_bind_ok _ _ q _ () _ (runM_tick_wf q s0 u hu)]
  rfl

theorem den_runs_assign (lay : Layouts) (E : Env) (ts : List (String × Expr))
    (vs : List (String × Val)) (h : PEF lay E ts vs) (hn : ∀ nv ∈ vs, nv.1 ∈ E.map (·.1)) :
    Runs lay (fun d => execStmtD d E (.assign ts)) 1 (.next (assignAll E vs)) := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  exact exec_assign d' E ts q s0 t ht vs (hD d' (by omega) q _ hq) hn

/-- One binding of a `match` arm, as the evaluator's `foldlM` makes it. -/
def den_bindStep (c : String) (fs : List (String × Val)) : Env → String × String → EvalM Env :=
  fun env (f, l) =>
    match fs.lookup f with
    | some v => pure ((l, v) :: env)
    | none => failWith s!"a match on {c} binds {f}, which it does not have"

theorem den_bindArms (c : String) (fs : List (String × Val)) (q : Program) (s : EvalState) :
    ∀ (binds : List (String × String)) (E E' : Env), bindArms fs binds E = some E' →
    runM (binds.foldlM (den_bindStep c fs) E) q s = .ok (E', s) := by
  intro binds
  induction binds with
  | nil => intro E E' h; cases h; rfl
  | cons b bs ih =>
    intro E E' h
    obtain ⟨f, l⟩ := b
    rw [List.foldlM_cons]
    unfold bindArms at h
    cases hl : fs.lookup f with
    | none => rw [hl] at h; cases h
    | some v =>
      rw [hl] at h
      have h1 : runM (den_bindStep c fs E (f, l)) q s = .ok ((l, v) :: E, s) := by
        unfold den_bindStep; dsimp only; rw [hl]; rfl
      rw [runM_bind_ok _ _ q s _ s h1]
      exact ih _ _ h

theorem den_exec_match (d : Nat) (E : Env) (sc : Expr) (ty : Ty) (arms : List Arm)
    (dflt : Option (List Stmt)) :
    execStmtD (d + 1) E (.match_ sc ty arms dflt) = (do
      tick
      let (c, fs) ← ctorOf (← evalExprD d E sc)
      match findArm arms c with
      | some (.mk _ binds body) =>
        let env' ← binds.foldlM (init := E) (den_bindStep c fs)
        scopedBlockD d E env' body
      | none =>
        match dflt with
        | some b => scopedBlockD d E E b
        | none => failWith s!"no arm of the match matches {c}") := rfl

theorem den_runs_match_arm (lay : Layouts) (E : Env) (sc : Expr) (ty : Ty) (arms : List Arm)
    (dflt : Option (List Stmt)) (v : Val) (c c' : String) (fs : List (String × Val))
    (binds : List (String × String)) (body : List Stmt) (E' : Env) (T : Nat) (fl : Flow)
    (hv : PE lay E sc v) (hc : ctorOf v = pure (c, fs))
    (hf : findArm arms c = some (.mk c' binds body)) (hb : bindArms fs binds E = some E')
    (h : Runs lay (fun d => execBlockD d E' body) T fl) :
    Runs lay (fun d => execStmtD d E (.match_ sc ty arms dflt)) (T + 1) (trimFlow E fl) := by
  obtain ⟨D, hD⟩ := runs_scoped lay E E' body T fl h
  obtain ⟨D1, hD1⟩ := hv
  refine ⟨max D1 D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  show runM (execStmtD (d' + 1) E (.match_ sc ty arms dflt)) q (wf s0 t) = _
  rw [den_exec_match, runM_bind_ok _ _ q _ () _ (runM_tick_wf q s0 t (by omega)),
    runM_bind_ok _ _ q _ _ _ (hD1 d' (by omega) q (wf s0 (t - 1)) hq),
    runM_bind_ok _ _ q _ (c, fs) (wf s0 (t - 1)) (by rw [hc]; rfl)]
  dsimp only
  rw [hf]
  dsimp only
  rw [runM_bind_ok _ _ q _ E' _ (den_bindArms c fs q _ binds E E' hb),
    hD d' (by omega) q s0 (t - 1) hq (by omega)]
  have : t - (T + 1) = t - 1 - T := by omega
  rw [this]

theorem den_runs_match_dflt (lay : Layouts) (E : Env) (sc : Expr) (ty : Ty) (arms : List Arm)
    (b : List Stmt) (v : Val) (c : String) (fs : List (String × Val)) (T : Nat) (fl : Flow)
    (hv : PE lay E sc v) (hc : ctorOf v = pure (c, fs)) (hf : findArm arms c = none)
    (h : Runs lay (fun d => execBlockD d E b) T fl) :
    Runs lay (fun d => execStmtD d E (.match_ sc ty arms (some b))) (T + 1) (trimFlow E fl) := by
  obtain ⟨D, hD⟩ := runs_scoped lay E E b T fl h
  obtain ⟨D1, hD1⟩ := hv
  refine ⟨max D1 D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  show runM (execStmtD (d' + 1) E (.match_ sc ty arms (some b))) q (wf s0 t) = _
  rw [den_exec_match, runM_bind_ok _ _ q _ () _ (runM_tick_wf q s0 t (by omega)),
    runM_bind_ok _ _ q _ _ _ (hD1 d' (by omega) q (wf s0 (t - 1)) hq),
    runM_bind_ok _ _ q _ (c, fs) (wf s0 (t - 1)) (by rw [hc]; rfl)]
  dsimp only
  rw [hf]
  dsimp only
  rw [hD d' (by omega) q s0 (t - 1) hq (by omega)]
  have : t - (T + 1) = t - 1 - T := by omega
  rw [this]

theorem den_runs_loop_next (lay : Layouts) (outer e : Env) (body : List Stmt) (T1 T2 : Nat) (r : Flow)
    (h1 : Runs lay (fun d => scopedBlockD d outer outer body) T1 (.next e))
    (h2 : Runs lay (fun d => runLoopD d e body) T2 r) :
    Runs lay (fun d => runLoopD d outer body) (1 + T1 + T2) r := by
  obtain ⟨D1, hD1⟩ := h1
  obtain ⟨D2, hD2⟩ := h2
  refine ⟨max D1 D2 + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have e' : runLoopD (d' + 1) outer body = (tick >>= fun _ => scopedBlockD d' outer outer body >>= fun fl =>
      match fl with
      | .ret v => pure (Flow.ret v)
      | .next e | .cont e => runLoopD d' e body) := rfl
  show runM (runLoopD (d' + 1) outer body) q (wf s0 t) = _
  rw [e', runM_bind_ok _ _ q _ () _ (runM_tick_wf q s0 t (by omega)),
    runM_bind_ok _ _ q _ _ _ (hD1 d' (by omega) q s0 (t - 1) hq (by omega))]
  have := hD2 d' (by omega) q s0 (t - 1 - T1) hq (by omega)
  have h3 : t - (1 + T1 + T2) = t - 1 - T1 - T2 := by omega
  rw [h3]
  exact this

/-! ## The theorem -/

theorem ex_den {lay : Layouts} {g : G} {o : O} (h : Ex lay g o) : Den lay g o := by
  induction h with
  | var hl hu => exact PE_var _ _ _ _ hl hu
  | lit => exact PE_lit _ _ _
  | prim hst _ hv _ ih => exact den_prim _ _ _ _ _ _ hst ih hv
  | and_t _ _ iha ihb => exact den_and_t _ _ _ _ _ iha ihb
  | and_f _ iha => exact den_and_f _ _ _ _ iha
  | or_t _ iha => exact den_or_t _ _ _ _ iha
  | or_f _ _ iha ihb => exact den_or_f _ _ _ _ _ iha ihb
  | field _ hf ih => exact den_field _ _ _ _ _ _ ih hf
  | construct _ ih => exact den_construct _ _ _ _ _ _ ih
  | lnil => exact PEL_nil _ _
  | lcons _ _ ih1 ih2 => exact PEL_cons _ _ _ _ _ _ ih1 ih2
  | fnil => exact den_PEF_nil _ _
  | fcons _ _ ih1 ih2 => exact den_PEF_cons _ _ _ _ _ _ _ ih1 ih2
  | let_ _ ih => exact ⟨_, runs_let _ _ _ _ _ _ ih⟩
  | var_ _ ih => exact ⟨_, runs_var _ _ _ _ _ _ ih⟩
  | declare => exact ⟨_, den_runs_declare _ _ _ _⟩
  | assign _ hn ih => exact ⟨_, den_runs_assign _ _ _ _ ih hn⟩
  | if_t _ _ ihc ihb =>
    obtain ⟨T, hT⟩ := ihb
    exact ⟨_, runs_if_true _ _ _ _ _ _ _ ihc (runs_scoped _ _ _ _ _ _ hT)⟩
  | if_f _ _ ihc ihb =>
    obtain ⟨T, hT⟩ := ihb
    exact ⟨_, runs_if_false _ _ _ _ _ _ _ ihc (runs_scoped _ _ _ _ _ _ hT)⟩
  | match_arm _ hc hf hb _ ihv ihb =>
    obtain ⟨T, hT⟩ := ihb
    exact ⟨_, den_runs_match_arm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihv hc hf hb hT⟩
  | match_dflt _ hc hf _ ihv ihb =>
    obtain ⟨T, hT⟩ := ihb
    exact ⟨_, den_runs_match_dflt _ _ _ _ _ _ _ _ _ _ _ ihv hc hf hT⟩
  | loop _ ih =>
    obtain ⟨T, hT⟩ := ih
    exact ⟨_, runs_loop_stmt _ _ _ _ _ hT⟩
  | cont => exact ⟨_, runs_continue _ _⟩
  | ret _ ih => exact ⟨_, runs_return _ _ _ _ ih⟩
  | bnil => exact ⟨_, runs_nil _ _⟩
  | bnext _ _ ih1 ih2 =>
    obtain ⟨T1, h1⟩ := ih1
    obtain ⟨T2, h2⟩ := ih2
    exact ⟨_, runs_cons_next _ _ _ _ _ _ _ _ h1 h2⟩
  | bstop _ hn ih =>
    obtain ⟨T, hT⟩ := ih
    exact ⟨_, runs_cons_stop _ _ _ _ _ _ hn hT⟩
  | @lp_ret E _ _ _ _ htr ih =>
    obtain ⟨T, hT⟩ := ih
    have hs := runs_scoped _ E _ _ _ _ hT
    rw [htr] at hs
    exact ⟨_, runs_loop_ret _ _ _ _ _ hs⟩
  | @lp_next E _ _ _ _ _ htr _ ih1 ih2 =>
    obtain ⟨T1, h1⟩ := ih1
    obtain ⟨T2, h2⟩ := ih2
    have hs := runs_scoped _ E _ _ _ _ h1
    rcases htr with htr | htr
    · rw [htr] at hs
      exact ⟨_, den_runs_loop_next _ _ _ _ _ _ _ hs h2⟩
    · rw [htr] at hs
      exact ⟨_, runs_loop_cont _ _ _ _ _ _ _ hs h2⟩


end Correctness.Passes.UR
