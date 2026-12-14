import Correctness.Eval.Combinators

/-!
# Big-step runs of the evaluator (proofs-0.8 M3, Machine)

`Leanto/Machine.lean` rewrites a body into straight-line glue (stack pushes and
pops, `pc` and `frames` updates, an `if` chain on `pc`) around the statements the
user's body already had. A proof about it needs the evaluator's behaviour on
that glue without counting depth indices by hand, so this file states runs as
relations with an existential depth index (`RunE`, `RunS`, `RunB`, `RunScoped`,
`RunLoop`), proves the introduction rules the glue needs, and assumes one
thing about the evaluator: that a run that returns at depth `d` returns the same
at any larger depth (`DepthMono`; `Correctness/Passes/MachineMono.lean` derives it
from `Correctness/Eval/Fuel.lean`, under that file's `ProbeZero`).

Nothing here is about `Machine` itself.
-/

namespace Correctness.Passes

open Leanto.IR Leanto.IR.Eval Correctness.Eval

/-- `env` with the first binding of `n` replaced by `v` (`assignVar`, as a function). -/
def setVar : Env → String → Val → Env
  | [], _, _ => []
  | (k, w) :: rest, n, v => if k == n then (k, v) :: rest else (k, w) :: setVar rest n v

theorem assignVar_go (n : String) (v : Val) (env : Env) :
    assignVar.go n v env = setVar env n v := by
  induction env with
  | nil => rfl
  | cons h t ih => obtain ⟨k, w⟩ := h; simp [assignVar.go, setVar, ih]

theorem assignVar_ok (p : Program) (s : EvalState) (env : Env) (n : String) (v : Val)
    (h : env.any (·.1 == n) = true) :
    runM (assignVar env n v) p s = .ok (setVar env n v, s) := by
  unfold assignVar
  simp [h, assignVar_go]
  rfl

/-- Larger depth indices give the same results (the fact `Correctness/Eval/Fuel.lean`
proves of every depth-indexed function, as `GoodAt` with no extra fuel). -/
structure DepthMono : Prop where
  expr_ : ∀ (env : Env) (e : Expr) (d d' : Nat) (p : Program) (s : EvalState) (r : Val × EvalState),
    d ≤ d' → runM (evalExprD d env e) p s = .ok r → runM (evalExprD d' env e) p s = .ok r
  stmt_ : ∀ (env : Env) (st : Stmt) (d d' : Nat) (p : Program) (s : EvalState) (r : Flow × EvalState),
    d ≤ d' → runM (execStmtD d env st) p s = .ok r → runM (execStmtD d' env st) p s = .ok r
  block_ : ∀ (env : Env) (b : List Stmt) (d d' : Nat) (p : Program) (s : EvalState) (r : Flow × EvalState),
    d ≤ d' → runM (execBlockD d env b) p s = .ok r → runM (execBlockD d' env b) p s = .ok r
  scoped_ : ∀ (outer inner : Env) (b : List Stmt) (d d' : Nat) (p : Program) (s : EvalState) (r : Flow × EvalState),
    d ≤ d' → runM (scopedBlockD d outer inner b) p s = .ok r → runM (scopedBlockD d' outer inner b) p s = .ok r
  loop_ : ∀ (outer : Env) (b : List Stmt) (d d' : Nat) (p : Program) (s : EvalState) (r : Flow × EvalState),
    d ≤ d' → runM (runLoopD d outer b) p s = .ok r → runM (runLoopD d' outer b) p s = .ok r
  call_ : ∀ (dec : FnDecl) (args : List Val) (d d' : Nat) (p : Program) (s : EvalState) (r : Val × EvalState),
    d ≤ d' → runM (callFnD d dec args) p s = .ok r → runM (callFnD d' dec args) p s = .ok r

section Runs

variable (p : Program)

/-- The expression evaluates to `v` from `s`, ending in `s1`. -/
def RunE (env : Env) (e : Expr) (s : EvalState) (v : Val) (s1 : EvalState) : Prop :=
  ∃ d, runM (evalExprD d env e) p s = .ok (v, s1)

def RunS (env : Env) (st : Stmt) (s : EvalState) (fl : Flow) (s1 : EvalState) : Prop :=
  ∃ d, runM (execStmtD d env st) p s = .ok (fl, s1)

def RunB (env : Env) (b : List Stmt) (s : EvalState) (fl : Flow) (s1 : EvalState) : Prop :=
  ∃ d, runM (execBlockD d env b) p s = .ok (fl, s1)

def RunScoped (outer inner : Env) (b : List Stmt) (s : EvalState) (fl : Flow) (s1 : EvalState) : Prop :=
  ∃ d, runM (scopedBlockD d outer inner b) p s = .ok (fl, s1)

def RunLoop (outer : Env) (b : List Stmt) (s : EvalState) (fl : Flow) (s1 : EvalState) : Prop :=
  ∃ d, runM (runLoopD d outer b) p s = .ok (fl, s1)

def RunCall (dec : FnDecl) (args : List Val) (s : EvalState) (v : Val) (s1 : EvalState) : Prop :=
  ∃ d, runM (callFnD d dec args) p s = .ok (v, s1)

variable {p}

/-- The state after a `tick`. -/
def tickS (s : EvalState) : EvalState := { s with fuel := s.fuel - 1 }

theorem tick_ok (s : EvalState) (h : s.fuel ≠ 0) : runM tick p s = .ok ((), tickS s) :=
  runM_tick_succ p s h

/-! ### Expressions -/

theorem RunE.var {env : Env} {x : String} {v : Val} (s : EvalState) (h : env.lookup x = some v)
    (hu : v ≠ .undef) : RunE p env (.var x) s v s :=
  ⟨1, by
    have e : evalExprD 1 env (.var x) = lookupVar env x := rfl
    rw [e]; unfold lookupVar; rw [h]
    cases v <;> first | exact absurd rfl hu | rfl⟩

theorem RunE.lit (env : Env) (l : Lit) (s : EvalState) : RunE p env (.lit l) s (litVal l) s :=
  ⟨1, rfl⟩

/-! ### Statements -/

theorem RunS.declare (env : Env) (n : String) (t : Ty) (s : EvalState) (h : s.fuel ≠ 0) :
    RunS p env (.declare n t) s (.next ((n, .undef) :: env)) (tickS s) :=
  ⟨1, by
    have e : execStmtD 1 env (.declare n t) = (tick >>= fun _ => pure (Flow.next ((n, Val.undef) :: env))) := rfl
    rw [e, runM_bind_ok _ _ p s _ _ (tick_ok s h)]
    rfl⟩

theorem RunS.continue_ (env : Env) (s : EvalState) : RunS p env .continue_ s (.cont env) s :=
  ⟨1, rfl⟩

theorem RunS.return_ {env : Env} {e : Expr} {v : Val} {s s1 : EvalState} (h : RunE p env e s v s1) :
    RunS p env (.return_ e) s (.ret v) s1 := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d + 1, ?_⟩
  have hx : execStmtD (d + 1) env (.return_ e) = (evalExprD d env e >>= fun v => pure (Flow.ret v)) := rfl
  rw [hx, runM_bind_ok _ _ p s _ _ hd]
  rfl

theorem RunS.let_ {env : Env} {n : String} {t : Ty} {e : Expr} {v : Val} {s s1 : EvalState}
    (hf : s.fuel ≠ 0) (h : RunE p env e (tickS s) v s1) :
    RunS p env (.let_ n t e) s (.next ((n, coerce t v) :: env)) s1 := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d + 1, ?_⟩
  have hx : execStmtD (d + 1) env (.let_ n t e) =
      (tick >>= fun _ => evalExprD d env e >>= fun v => pure (Flow.next ((n, coerce t v) :: env))) := rfl
  rw [hx, runM_bind_ok _ _ p s _ _ (tick_ok s hf), runM_bind_ok _ _ p _ _ _ hd]
  rfl

theorem RunS.var_ {env : Env} {n : String} {t : Ty} {e : Expr} {v : Val} {s s1 : EvalState}
    (hf : s.fuel ≠ 0) (h : RunE p env e (tickS s) v s1) :
    RunS p env (.var_ n t e) s (.next ((n, coerce t v) :: env)) s1 := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d + 1, ?_⟩
  have hx : execStmtD (d + 1) env (.var_ n t e) =
      (tick >>= fun _ => evalExprD d env e >>= fun v => pure (Flow.next ((n, coerce t v) :: env))) := rfl
  rw [hx, runM_bind_ok _ _ p s _ _ (tick_ok s hf), runM_bind_ok _ _ p _ _ _ hd]
  rfl

/-- A one-target assignment (a push, a pop, a `pc` or `frames` update). -/
theorem RunS.assign1 {env : Env} {n : String} {e : Expr} {v : Val} {s s1 : EvalState}
    (hf : s.fuel ≠ 0) (hn : env.any (·.1 == n) = true) (h : RunE p env e (tickS s) v s1) :
    RunS p env (.assign [(n, e)]) s (.next (setVar env n v)) s1 := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d + 1, ?_⟩
  have hx : execStmtD (d + 1) env (.assign [(n, e)]) =
      (tick >>= fun _ =>
        ([(n, e)].mapM fun (n, e) => do pure (n, ← evalExprD d env e)) >>= fun vs =>
        vs.foldlM (fun env (n, v) => assignVar env n v) env >>= fun env' => pure (Flow.next env')) := rfl
  have hm : runM ([(n, e)].mapM fun (n, e) => do pure (n, ← evalExprD d env e)) p (tickS s) = .ok ([(n, v)], s1) := by
    simp only [List.mapM_cons, List.mapM_nil]
    rw [runM_bind_ok _ _ p _ (n, v) s1 (by
      rw [runM_bind_ok _ _ p _ v s1 hd]; rfl)]
    rfl
  rw [hx, runM_bind_ok _ _ p s _ _ (tick_ok s hf), runM_bind_ok _ _ p _ _ _ hm]
  have hf2 : runM (([(n, v)] : List (String × Val)).foldlM (fun env (n, v) => assignVar env n v) env) p s1
      = .ok (setVar env n v, s1) := by
    simp only [List.foldlM]
    rw [runM_bind_ok _ _ p s1 _ s1 (assignVar_ok p s1 env n v hn)]
    rfl
  rw [runM_bind_ok _ _ p _ _ _ hf2]
  rfl

/-! ### Blocks, `if`, scopes and loops (these need larger depth indices to agree) -/

theorem runM_bind_inv {α β : Type} (x : EvalM α) (f : α → EvalM β) (p : Program) (s : EvalState)
    (r : β × EvalState) (h : runM (x >>= f) p s = .ok r) :
    ∃ a s1, runM x p s = .ok (a, s1) ∧ runM (f a) p s1 = .ok r := by
  unfold runM at *
  rw [bind_run_eq] at h
  cases hx : (x.run p).run s with
  | error e => rw [hx] at h; cases h
  | ok v => obtain ⟨a, s1⟩ := v; rw [hx] at h; exact ⟨a, s1, rfl, h⟩

theorem execBlockD_nil (d : Nat) (env : Env) : execBlockD d env [] = pure (.next env) := by
  cases d <;> rfl

theorem RunB.nil (env : Env) (s : EvalState) : RunB p env [] s (.next env) s := ⟨0, rfl⟩

theorem RunB.last {env : Env} {st : Stmt} {s s1 : EvalState} {fl : Flow} (h : RunS p env st s fl s1) :
    RunB p env [st] s fl s1 := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d + 1, ?_⟩
  have hx : execBlockD (d + 1) env [st] = (execStmtD d env st >>= fun fl => match fl with
      | .next env' => execBlockD d env' []
      | fl => pure fl) := rfl
  rw [hx, runM_bind_ok _ _ p s _ _ hd]
  cases fl with
  | next e => simp only [execBlockD_nil]; rfl
  | ret v => rfl
  | cont e => rfl

theorem RunB.stop {env : Env} {st : Stmt} {rest : List Stmt} {s s1 : EvalState} {fl : Flow}
    (h : RunS p env st s fl s1) (hn : ∀ e, fl ≠ .next e) : RunB p env (st :: rest) s fl s1 := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d + 1, ?_⟩
  have hx : execBlockD (d + 1) env (st :: rest) = (execStmtD d env st >>= fun fl => match fl with
      | .next env' => execBlockD d env' rest
      | fl => pure fl) := rfl
  rw [hx, runM_bind_ok _ _ p s _ _ hd]
  cases fl with
  | next e => exact absurd rfl (hn e)
  | ret v => rfl
  | cont e => rfl

variable (hM : DepthMono)
include hM

theorem RunB.cons {env env' : Env} {st : Stmt} {rest : List Stmt} {s s1 s2 : EvalState} {fl : Flow}
    (h1 : RunS p env st s (.next env') s1) (h2 : RunB p env' rest s1 fl s2) :
    RunB p env (st :: rest) s fl s2 := by
  obtain ⟨d1, hd1⟩ := h1
  obtain ⟨d2, hd2⟩ := h2
  refine ⟨max d1 d2 + 1, ?_⟩
  have hx : execBlockD (max d1 d2 + 1) env (st :: rest) = (execStmtD (max d1 d2) env st >>= fun fl => match fl with
      | .next env' => execBlockD (max d1 d2) env' rest
      | fl => pure fl) := rfl
  rw [hx, runM_bind_ok _ _ p s _ _ (hM.stmt_ _ _ _ _ _ _ _ (Nat.le_max_left _ _) hd1)]
  exact hM.block_ _ _ _ _ _ _ _ (Nat.le_max_right _ _) hd2

theorem RunS.if_ {env : Env} {c : Expr} {t e : List Stmt} {b : Bool} {s s1 s2 : EvalState} {fl : Flow}
    (hf : s.fuel ≠ 0) (hc : RunE p env c (tickS s) (.bool b) s1)
    (hb : RunScoped p env env (if b then t else e) s1 fl s2) : RunS p env (.if_ c t e) s fl s2 := by
  obtain ⟨d1, hd1⟩ := hc
  obtain ⟨d2, hd2⟩ := hb
  refine ⟨max d1 d2 + 1, ?_⟩
  have hx : execStmtD (max d1 d2 + 1) env (.if_ c t e) =
      (tick >>= fun _ => evalExprD (max d1 d2) env c >>= fun v => match v with
        | .bool true => scopedBlockD (max d1 d2) env env t
        | .bool false => scopedBlockD (max d1 d2) env env e
        | v => failWith s!"an if on {v.describe}") := rfl
  rw [hx, runM_bind_ok _ _ p s _ _ (tick_ok s hf),
    runM_bind_ok _ _ p _ _ _ (hM.expr_ _ _ _ _ _ _ _ (Nat.le_max_left _ _) hd1)]
  have h2 := hM.scoped_ _ _ _ _ _ _ _ _ (Nat.le_max_right d1 d2) hd2
  cases b <;> exact h2

/-- What leaving a scope does to the flow: the bindings the block prepended are dropped. -/
def trimFlow (outer : Env) : Flow → Flow
  | .next e => .next (e.drop (e.length - outer.length))
  | .cont e => .cont (e.drop (e.length - outer.length))
  | .ret v => .ret v

omit hM in
/-- `evalExprD` of a primitive that is not the lazy `&&`/`||` evaluates every argument first. -/
theorem evalExprD_prim (d : Nat) (env : Env) (op : Prim) (args : List Expr)
    (h : (op ≠ .bool_and ∧ op ≠ .bool_or) ∨ args.length ≠ 2) :
    evalExprD (d+1) env (.prim op args) =
      (args.mapM (evalExprD d env) >>= fun vs => evalPrim (applyValD d) op vs) := by
  rcases h with h | h
  · cases op <;> first | rfl | (exfalso; simp_all)
  · match args, h with
    | [], _ => cases op <;> rfl
    | [_], _ => cases op <;> rfl
    | _ :: _ :: _ :: _, _ => cases op <;> rfl

omit hM in
/-- A primitive of no arguments. -/
theorem RunE.prim0 {env : Env} {op : Prim} {w : Val} {s s1 : EvalState}
    (hop : ∀ apply, runM (evalPrim apply op []) p s = .ok (w, s1)) :
    RunE p env (.prim op []) s w s1 := by
  refine ⟨1 + 1, ?_⟩
  have hx : evalExprD (1 + 1) env (.prim op []) =
      (([] : List Expr).mapM (evalExprD 1 env) >>= fun vs => evalPrim (applyValD 1) op vs) :=
    evalExprD_prim 1 env op [] (Or.inr (by simp))
  rw [hx, runM_bind_ok _ _ p s [] s rfl]
  exact hop _

omit hM in
theorem RunE.prim1 {env : Env} {op : Prim} {a : Expr} {va w : Val} {s s1 s2 : EvalState}
    (ha : RunE p env a s va s1) (hop : ∀ apply, runM (evalPrim apply op [va]) p s1 = .ok (w, s2)) :
    RunE p env (.prim op [a]) s w s2 := by
  obtain ⟨da, hda⟩ := ha
  refine ⟨da + 1, ?_⟩
  have hx : evalExprD (da + 1) env (.prim op [a]) =
      (([a]).mapM (evalExprD da env) >>= fun vs => evalPrim (applyValD da) op vs) :=
    evalExprD_prim da env op [a] (Or.inr (by simp))
  have hm : runM ([a].mapM (evalExprD da env)) p s = .ok ([va], s1) := by
    have hy : [a].mapM (evalExprD da env) = (evalExprD da env a >>= fun x => pure [x]) := rfl
    rw [hy, runM_bind_ok _ _ p s _ _ hda]; rfl
  rw [hx, runM_bind_ok _ _ p s _ _ hm]
  exact hop _

theorem RunE.prim2 {env : Env} {op : Prim} {a b : Expr} {va vb w : Val} {s s1 s2 s3 : EvalState}
    (hn : op ≠ .bool_and ∧ op ≠ .bool_or) (ha : RunE p env a s va s1) (hb : RunE p env b s1 vb s2)
    (hop : ∀ apply, runM (evalPrim apply op [va, vb]) p s2 = .ok (w, s3)) :
    RunE p env (.prim op [a, b]) s w s3 := by
  obtain ⟨da, hda⟩ := ha
  obtain ⟨db, hdb⟩ := hb
  refine ⟨max da db + 1, ?_⟩
  have hx : evalExprD (max da db + 1) env (.prim op [a, b]) =
      ([a, b].mapM (evalExprD (max da db) env) >>= fun vs => evalPrim (applyValD (max da db)) op vs) :=
    evalExprD_prim _ env op [a, b] (Or.inl hn)
  have hm : runM ([a, b].mapM (evalExprD (max da db) env)) p s = .ok ([va, vb], s2) := by
    have hy : [a, b].mapM (evalExprD (max da db) env) =
        (evalExprD (max da db) env a >>= fun x => evalExprD (max da db) env b >>= fun y => pure [x, y]) := rfl
    rw [hy, runM_bind_ok _ _ p s _ _ (hM.expr_ _ _ _ _ _ _ _ (Nat.le_max_left _ _) hda),
      runM_bind_ok _ _ p _ _ _ (hM.expr_ _ _ _ _ _ _ _ (Nat.le_max_right _ _) hdb)]
    rfl
  rw [hx, runM_bind_ok _ _ p s _ _ hm]
  exact hop _

omit hM in
theorem RunScoped.of_block {outer inner : Env} {b : List Stmt} {s s1 : EvalState} {fl : Flow}
    (h : RunB p inner b s fl s1) : RunScoped p outer inner b s (trimFlow outer fl) s1 := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d + 1, ?_⟩
  have hx : scopedBlockD (d + 1) outer inner b = (execBlockD d inner b >>= fun fl =>
      match fl with
      | .next e => pure (Flow.next (e.drop (e.length - outer.length)))
      | .cont e => pure (Flow.cont (e.drop (e.length - outer.length)))
      | .ret v => pure (Flow.ret v)) := rfl
  rw [hx, runM_bind_ok _ _ p s _ _ hd]
  cases fl <;> rfl

omit hM in
theorem RunLoop.ret {outer : Env} {body : List Stmt} {v : Val} {s s1 : EvalState}
    (hf : s.fuel ≠ 0) (h : RunScoped p outer outer body (tickS s) (.ret v) s1) :
    RunLoop p outer body s (.ret v) s1 := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d + 1, ?_⟩
  have hx : runLoopD (d + 1) outer body = (tick >>= fun _ => scopedBlockD d outer outer body >>= fun fl =>
      match fl with
      | .ret v => pure (Flow.ret v)
      | .next e | .cont e => runLoopD d e body) := rfl
  rw [hx, runM_bind_ok _ _ p s _ _ (tick_ok s hf), runM_bind_ok _ _ p _ _ _ hd]
  rfl

theorem RunLoop.cont {outer e : Env} {body : List Stmt} {s s1 s2 : EvalState} {fl : Flow}
    (hf : s.fuel ≠ 0) (h : RunScoped p outer outer body (tickS s) (.cont e) s1)
    (h2 : RunLoop p e body s1 fl s2) : RunLoop p outer body s fl s2 := by
  obtain ⟨d1, hd1⟩ := h
  obtain ⟨d2, hd2⟩ := h2
  refine ⟨max d1 d2 + 1, ?_⟩
  have hx : runLoopD (max d1 d2 + 1) outer body = (tick >>= fun _ => scopedBlockD (max d1 d2) outer outer body >>= fun fl =>
      match fl with
      | .ret v => pure (Flow.ret v)
      | .next e | .cont e => runLoopD (max d1 d2) e body) := rfl
  rw [hx, runM_bind_ok _ _ p s _ _ (tick_ok s hf),
    runM_bind_ok _ _ p _ _ _ (hM.scoped_ _ _ _ _ _ _ _ _ (Nat.le_max_left _ _) hd1)]
  exact hM.loop_ _ _ _ _ _ _ _ (Nat.le_max_right _ _) hd2

end Runs

end Correctness.Passes
