import Correctness.Eval.Fuel

/-!
# Unrecurse: the stack machine against the recursion (proofs-0.8 M3, second part)

Work in progress; see the module docstring at the end of the file.
-/

namespace Correctness.Passes

open Leanto.IR Leanto.IR.Eval Correctness.Eval

/-! ## The monad -/

theorem runM_bind_inv {α β : Type} (x : EvalM α) (f : α → EvalM β) (p : Program) (s : EvalState)
    (b : β) (s2 : EvalState) (h : runM (x >>= f) p s = .ok (b, s2)) :
    ∃ a s1, runM x p s = .ok (a, s1) ∧ runM (f a) p s1 = .ok (b, s2) := by
  unfold runM at *
  rw [bind_run_eq] at h
  cases hx : (x.run p).run s with
  | error e => rw [hx] at h; cases h
  | ok r => obtain ⟨a, s1⟩ := r; rw [hx] at h; exact ⟨a, s1, rfl, h⟩

theorem runM_throw {α : Type} (e : Fault) (p : Program) (s : EvalState) :
    runM (throw e : EvalM α) p s = .error e := rfl

theorem runM_pure {α : Type} (a : α) (p : Program) (s : EvalState) :
    runM (pure a : EvalM α) p s = .ok (a, s) := rfl

theorem runM_try_rethrow {α : Type} (x : EvalM α) (f : Fault → Fault) (p : Program) (s : EvalState)
    (r : α × EvalState) (h : runM (tryCatch x (fun e => throw (f e))) p s = .ok r) :
    runM x p s = .ok r := by
  cases hx : runM x p s with
  | error e => rw [runM_try_error x _ p s e hx, runM_throw] at h; cases h
  | ok r' => rw [runM_try_ok x _ p s r' hx] at h; cases h; rfl

theorem runM_tick_ok (p : Program) (s : EvalState) (h : 1 ≤ s.fuel) :
    runM tick p s = .ok ((), { s with fuel := s.fuel - 1 }) :=
  runM_tick_succ p s (by omega)

theorem runM_tick_inv (p : Program) (s s1 : EvalState) (u : Unit) (h : runM tick p s = .ok (u, s1)) :
    1 ≤ s.fuel ∧ s1 = { s with fuel := s.fuel - 1 } := by
  by_cases hf : s.fuel = 0
  · rw [runM_tick_zero p s hf] at h; cases h
  · rw [runM_tick_succ p s hf] at h
    cases h
    exact ⟨by omega, rfl⟩

/-! ## Stack primitives and the arithmetic the machine uses -/

theorem arms_stack_push (ap : Val → List Val → EvalM Val) (l : List Val) (x : Val) :
    evalPrimArms ap .stack_push [.list l, x] = pure (.list (x :: l)) := by
  unfold evalPrimArms; dsimp only; rfl

theorem arms_stack_top (ap : Val → List Val → EvalM Val) (x : Val) (l : List Val) :
    evalPrimArms ap .stack_top [.list (x :: l)] = pure x := by
  unfold evalPrimArms; dsimp only; rfl

theorem arms_stack_pop (ap : Val → List Val → EvalM Val) (x : Val) (l : List Val) :
    evalPrimArms ap .stack_pop [.list (x :: l)] = pure (.list l) := by
  unfold evalPrimArms; dsimp only; rfl

theorem arms_stack_new (ap : Val → List Val → EvalM Val) :
    evalPrimArms ap .stack_new [] = pure (.list []) := by
  unfold evalPrimArms; dsimp only <;> rfl

theorem arms_nat_eq (ap : Val → List Val → EvalM Val) (a b : Nat) :
    evalPrimArms ap .nat_eq [.nat a, .nat b] = pure (.bool (decide (a = b))) := by
  unfold evalPrimArms; dsimp only; rfl

theorem arms_nat_add (ap : Val → List Val → EvalM Val) (a b : Nat) :
    evalPrimArms ap .nat_add [.nat a, .nat b] = pure (.nat (a + b)) := by
  unfold evalPrimArms; dsimp only; rfl

theorem arms_nat_sub (ap : Val → List Val → EvalM Val) (a b : Nat) :
    evalPrimArms ap .nat_sub [.nat a, .nat b] = pure (.nat (a - b)) := by
  unfold evalPrimArms; dsimp only; rfl

/-- A primitive whose arm returns a value does so from any state, unchanged. -/
theorem runM_evalPrim_pure (ap : Val → List Val → EvalM Val) (op : Prim) (vs : List Val) (r : Val)
    (h : evalPrimArms ap op vs = pure r) (p : Program) (s : EvalState) :
    runM (evalPrim ap op vs) p s = .ok (r, s) := by
  rw [evalPrim_eq]
  exact runM_try_ok _ _ p s (r, s) (by rw [h]; rfl)

/-! ## Lookups -/

theorem mapM_nil' {α β : Type} (f : α → EvalM β) : ([] : List α).mapM f = pure [] := rfl

theorem runM_mapM_cons_inv {α β : Type} (f : α → EvalM β) (a : α) (l : List α) (p : Program)
    (s : EvalState) (vs : List β) (s2 : EvalState)
    (h : runM ((a :: l).mapM f) p s = .ok (vs, s2)) :
    ∃ b bs s1, runM (f a) p s = .ok (b, s1) ∧ runM (l.mapM f) p s1 = .ok (bs, s2) ∧ vs = b :: bs := by
  rw [List.mapM_cons] at h
  obtain ⟨b, s1, h1, h2⟩ := runM_bind_inv _ _ p s _ _ h
  obtain ⟨bs, s3, h3, h4⟩ := runM_bind_inv _ _ p s1 _ _ h2
  rw [runM_pure] at h4
  cases h4
  exact ⟨b, bs, s1, h1, h3, rfl⟩

theorem runM_mapM_cons_ok {α β : Type} (f : α → EvalM β) (a : α) (l : List α) (p : Program)
    (s s1 s2 : EvalState) (b : β) (bs : List β)
    (h1 : runM (f a) p s = .ok (b, s1)) (h2 : runM (l.mapM f) p s1 = .ok (bs, s2)) :
    runM ((a :: l).mapM f) p s = .ok (b :: bs, s2) := by
  rw [List.mapM_cons, runM_bind_ok _ _ p s b s1 h1, runM_bind_ok _ _ p s1 bs s2 h2]
  rfl


/-! ## Expressions that only read variables and compute -/

/-- Variables (of the names `S`), literals, and primitives of them: no call, no lambda. -/
inductive SimpleOn (S : String → Prop) : Expr → Prop
  | var (n : String) : S n → SimpleOn S (.var n)
  | lit (l : Lit) : SimpleOn S (.lit l)
  | prim (op : Prim) (as : List Expr) : (∀ a ∈ as, SimpleOn S a) → SimpleOn S (.prim op as)

theorem mapM_congr {α β : Type} (l : List α) (f g : α → EvalM β) (h : ∀ a ∈ l, f a = g a) :
    l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem mapM_map' {α β γ : Type} (l : List α) (g : α → β) (f : β → EvalM γ) :
    (l.map g).mapM f = l.mapM (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.mapM_cons, List.mapM_cons, ih]

/-- An expression of `SimpleOn S` is evaluated by the values of the names in `S` alone. -/
theorem eval_cong (S : String → Prop) : ∀ (d : Nat) (e : Expr) (E E' : Env),
    SimpleOn S e → (∀ n, S n → E.lookup n = E'.lookup n) → evalExprD d E e = evalExprD d E' e := by
  intro d
  induction d with
  | zero => intro e E E' _ _; simp [evalExprD]
  | succ d ih =>
    intro e E E' hs hl
    cases hs with
    | var n hn => simp only [evalExprD, lookupVar, hl n hn]
    | lit l => simp only [evalExprD]
    | prim op as has =>
      simp only [evalExprD]
      rw [mapM_congr as (evalExprD d E) (evalExprD d E') (fun a ha => ih a E E' (has a ha) hl)]

theorem renameExprs_eq (r : String → String) (as : List Expr) :
    renameExprs r as = as.map (renameExpr r) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [renameExprs, ih]

/-- The same, for a renamed expression in an environment that binds the new names
(to the same defined values: a fault message names the variable, so the actions are
equal only where the reads succeed). -/
theorem eval_ren (S : String → Prop) (r : String → String) : ∀ (d : Nat) (e : Expr) (E E' : Env),
    SimpleOn S e →
    (∀ n, S n → ∃ x, x ≠ .undef ∧ E.lookup n = some x ∧ E'.lookup (r n) = some x) →
    evalExprD d E' (renameExpr r e) = evalExprD d E e := by
  intro d
  induction d with
  | zero => intro e E E' hs _; cases hs <;> simp [renameExpr, evalExprD]
  | succ d ih =>
    intro e E E' hs hl
    cases hs with
    | var n hn =>
      obtain ⟨x, hx, h1, h2⟩ := hl n hn
      simp only [renameExpr, evalExprD, lookupVar, h1, h2]
    | lit l => simp only [renameExpr, evalExprD]
    | prim op as has =>
      simp only [renameExpr, evalExprD, renameExprs_eq, mapM_map']
      rw [mapM_congr as _ (evalExprD d E) (fun a ha => ih a E E' (has a ha) hl)]

/-- `e` has the value `x` in `E`, from every state and every program with these layouts, at
every depth from some depth on: the denotation of a state-free expression. -/
def PE (lay : Layouts) (E : Env) (e : Expr) (x : Val) : Prop :=
  ∃ D, ∀ d, D ≤ d → ∀ (q : Program) (s : EvalState), q.layouts = lay →
    runM (evalExprD d E e) q s = .ok (x, s)

/-- The same for a list of expressions evaluated in order. -/
def PEL (lay : Layouts) (E : Env) (es : List Expr) (xs : List Val) : Prop :=
  ∃ D, ∀ d, D ≤ d → ∀ (q : Program) (s : EvalState), q.layouts = lay →
    runM (es.mapM (evalExprD d E)) q s = .ok (xs, s)

/-- An expression that, wherever it succeeds, leaves the state alone, has a defined value, and
succeeds the same way from any state, program of the same layouts and larger depth. This is the
hypothesis the pass's reordering needs (as `StateFreeBool` in `Simplify`): it is not proved of
any primitive here. -/
def PureE (lay : Layouts) (e : Expr) : Prop :=
  ∀ (q : Program) (E : Env) (d : Nat) (s : EvalState) (x : Val) (s' : EvalState),
    q.layouts = lay → runM (evalExprD d E e) q s = .ok (x, s') →
    s' = s ∧ x ≠ .undef ∧ PE lay E e x

theorem PE_cong (lay : Layouts) (S : String → Prop) (E E' : Env) (e : Expr) (x : Val)
    (hs : SimpleOn S e) (hl : ∀ n, S n → E.lookup n = E'.lookup n) (h : PE lay E e x) :
    PE lay E' e x := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D, fun d hd q s hq => ?_⟩
  rw [← eval_cong S d e E E' hs hl]
  exact hD d hd q s hq

theorem PE_ren (lay : Layouts) (S : String → Prop) (r : String → String) (E E' : Env) (e : Expr)
    (x : Val) (hs : SimpleOn S e)
    (hl : ∀ n, S n → ∃ x, x ≠ .undef ∧ E.lookup n = some x ∧ E'.lookup (r n) = some x)
    (h : PE lay E e x) : PE lay E' (renameExpr r e) x := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D, fun d hd q s hq => ?_⟩
  rw [eval_ren S r d e E E' hs hl]
  exact hD d hd q s hq

theorem PE_unique (lay : Layouts) (E : Env) (e : Expr) (x y : Val) (p : Program)
    (hp : p.layouts = lay) (hx : PE lay E e x) (hy : PE lay E e y) : x = y := by
  obtain ⟨D1, h1⟩ := hx
  obtain ⟨D2, h2⟩ := hy
  have a := h1 (max D1 D2) (Nat.le_max_left _ _) p ⟨0, {}, {}, 0⟩ hp
  have b := h2 (max D1 D2) (Nat.le_max_right _ _) p ⟨0, {}, {}, 0⟩ hp
  rw [a] at b
  cases b
  rfl

theorem PE_var (lay : Layouts) (E : Env) (n : String) (x : Val) (h : E.lookup n = some x)
    (hx : x ≠ .undef) : PE lay E (.var n) x := by
  refine ⟨1, fun d hd q s _ => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simp only [evalExprD, lookupVar, h]
  cases x <;> first | exact absurd rfl hx | rfl


/-! ## The shape

A function whose body is one `if`: a base case that returns an expression, and a recursive
case that returns one primitive applied to one self call and to other operands,
`op (pre ++ [f args] ++ post)`. The pass rewrites it (one site, one saved variable `v`, a
parameter) to the loop below, up to the names it chooses. -/

/-- The parameters as the call binds them. -/
def bindParams (ps : List (String × Ty)) (as : List Val) : Env :=
  (ps.zip as).map fun ((n, t), v) => (n, coerce t v)

/-- The data of the shape. `rv` is the fresh name of the call's result, `v'` and `rv'` those of
the copies of `v` and `rv` in the unwinding code, `D`/`SK`/`RES` the depth, the stack and the
result. -/
structure Lin where
  fd : FnDecl
  c : Expr
  b : Expr
  op : Prim
  pre : List Expr
  post : List Expr
  args : List Expr
  v : String
  tyv : Ty
  rv : String
  D : String
  SK : String
  RES : String
  v' : String
  rv' : String

namespace Lin

def names (L : Lin) : List String := L.fd.params.map (·.1)

/-- The recursive case's value with the call's result as the variable `rv`. -/
def e' (L : Lin) : Expr := .prim L.op (L.pre ++ .var L.rv :: L.post)

def eFull (L : Lin) : Expr := .prim L.op (L.pre ++ .call L.fd.name L.args :: L.post)

/-- The body before the pass. -/
def origBody (L : Lin) : List Stmt := [.if_ L.c [.return_ L.b] [.return_ L.eFull]]

/-- The renaming of the unwinding copy. -/
def rn (L : Lin) (n : String) : String :=
  if n = L.v then L.v' else if n = L.rv then L.rv' else n

def K' (L : Lin) : Expr := renameExpr L.rn L.e'

def lit0 : Expr := .lit (.nat 0)
def lit1 : Expr := .lit (.nat 1)

/-- One round of the unwinding loop (`unwindFrom` in `Leanto/Unrecurse.lean`, one site). -/
def unwindBody (L : Lin) : List Stmt :=
  [.if_ (.prim .nat_eq [.var L.D, lit0]) [.return_ (.var L.RES)]
    [.assign [(L.D, .prim .nat_sub [.var L.D, lit1])],
     .let_ L.v' L.tyv (.prim .stack_top [.var L.SK]),
     .assign [(L.SK, .prim .stack_pop [.var L.SK])],
     .let_ L.rv' L.fd.ret (.var L.RES),
     .assign [(L.RES, L.K')],
     .continue_]]

/-- A base case: its value, then the unwinding loop. -/
def baseCode (L : Lin) : List Stmt :=
  [.var_ L.RES L.fd.ret L.b, .loop L.unwindBody]

/-- A site: save `v`, count the frame, pass the arguments, go round again. -/
def siteCode (L : Lin) : List Stmt :=
  [.assign [(L.SK, .prim .stack_push [.var L.SK, .var L.v])],
   .assign [(L.D, .prim .nat_add [.var L.D, lit1])],
   .assign (L.names.zip L.args),
   .continue_]

def loopBody (L : Lin) : List Stmt := [.if_ L.c L.baseCode L.siteCode]

/-- The body after the pass (before the cursors and the final names). -/
def coreBody (L : Lin) : List Stmt :=
  [.var_ L.SK (.list L.tyv) (.prim .stack_new []),
   .var_ L.D .nat lit0,
   .loop L.loopBody]

/-- The environment of the machine's loop: depth, stack of saved values, the parameters. -/
def menv (L : Lin) (S : List Val) (P : Env) : Env :=
  (L.D, .nat S.length) :: (L.SK, .list S) :: P

end Lin


/-! ## Statements, run forward

Every state of a machine run is the starting state with another fuel (the expressions are
state-free), so a run is described by the fuel it ends with. -/

/-- The state `s0` with `t` units of fuel. -/
def wf (s0 : EvalState) (t : Nat) : EvalState := { s0 with fuel := t }

@[simp] theorem wf_fuel (s0 : EvalState) (t : Nat) : (wf s0 t).fuel = t := rfl
@[simp] theorem wf_wf (s0 : EvalState) (a b : Nat) : wf (wf s0 a) b = wf s0 b := rfl

theorem runM_tick_wf (q : Program) (s0 : EvalState) (t : Nat) (h : 1 ≤ t) :
    runM tick q (wf s0 t) = .ok ((), wf s0 (t - 1)) :=
  runM_tick_succ q (wf s0 t) (by simp [wf]; omega)

/-- The flow of a scoped block: its bindings dropped. -/
def trimFlow (outer : Env) : Flow → Flow
  | .next e => .next (e.drop (e.length - outer.length))
  | .cont e => .cont (e.drop (e.length - outer.length))
  | .ret v => .ret v

theorem exec_cons_next (d : Nat) (env env' : Env) (st : Stmt) (rest : List Stmt) (q : Program)
    (s s1 : EvalState) (r : Except Fault (Flow × EvalState))
    (h : runM (execStmtD d env st) q s = .ok (.next env', s1))
    (h2 : runM (execBlockD d env' rest) q s1 = r) :
    runM (execBlockD (d + 1) env (st :: rest)) q s = r := by
  have e : execBlockD (d + 1) env (st :: rest) = (execStmtD d env st >>= fun fl => match fl with
      | .next env' => execBlockD d env' rest
      | fl => pure fl) := rfl
  rw [e, runM_bind_ok _ _ q s _ s1 h]
  exact h2

theorem exec_cons_stop (d : Nat) (env : Env) (st : Stmt) (rest : List Stmt) (q : Program)
    (s s1 : EvalState) (fl : Flow) (hn : ∀ e, fl ≠ .next e)
    (h : runM (execStmtD d env st) q s = .ok (fl, s1)) :
    runM (execBlockD (d + 1) env (st :: rest)) q s = .ok (fl, s1) := by
  have e : execBlockD (d + 1) env (st :: rest) = (execStmtD d env st >>= fun fl => match fl with
      | .next env' => execBlockD d env' rest
      | fl => pure fl) := rfl
  rw [e, runM_bind_ok _ _ q s _ s1 h]
  cases fl with
  | next e => exact absurd rfl (hn e)
  | ret v => rfl
  | cont e => rfl

theorem exec_nil (d : Nat) (env : Env) (q : Program) (s : EvalState) :
    runM (execBlockD d env []) q s = .ok (.next env, s) := by
  cases d <;> rfl

theorem scoped_ok (d : Nat) (outer inner : Env) (b : List Stmt) (q : Program) (s s1 : EvalState)
    (fl : Flow) (h : runM (execBlockD d inner b) q s = .ok (fl, s1)) :
    runM (scopedBlockD (d + 1) outer inner b) q s = .ok (trimFlow outer fl, s1) := by
  have e : scopedBlockD (d + 1) outer inner b = (execBlockD d inner b >>= fun fl =>
      match fl with
      | .next e => pure (Flow.next (e.drop (e.length - outer.length)))
      | .cont e => pure (Flow.cont (e.drop (e.length - outer.length)))
      | .ret v => pure (Flow.ret v)) := rfl
  rw [e, runM_bind_ok _ _ q s _ s1 h]
  cases fl <;> rfl

theorem exec_if_true (d : Nat) (env : Env) (c : Expr) (tb eb : List Stmt) (q : Program)
    (s0 : EvalState) (t : Nat) (ht : 1 ≤ t)
    (hc : runM (evalExprD d env c) q (wf s0 (t - 1)) = .ok (.bool true, wf s0 (t - 1))) :
    runM (execStmtD (d + 1) env (.if_ c tb eb)) q (wf s0 t) =
      runM (scopedBlockD d env env tb) q (wf s0 (t - 1)) := by
  have e : execStmtD (d + 1) env (.if_ c tb eb) = (tick >>= fun _ => evalExprD d env c >>= fun v =>
      match v with
      | .bool true => scopedBlockD d env env tb
      | .bool false => scopedBlockD d env env eb
      | v => failWith s!"an if on {v.describe}") := rfl
  rw [e, runM_bind_ok _ _ q _ () _ (runM_tick_wf q s0 t ht), runM_bind_ok _ _ q _ _ _ hc]

theorem exec_if_false (d : Nat) (env : Env) (c : Expr) (tb eb : List Stmt) (q : Program)
    (s0 : EvalState) (t : Nat) (ht : 1 ≤ t)
    (hc : runM (evalExprD d env c) q (wf s0 (t - 1)) = .ok (.bool false, wf s0 (t - 1))) :
    runM (execStmtD (d + 1) env (.if_ c tb eb)) q (wf s0 t) =
      runM (scopedBlockD d env env eb) q (wf s0 (t - 1)) := by
  have e : execStmtD (d + 1) env (.if_ c tb eb) = (tick >>= fun _ => evalExprD d env c >>= fun v =>
      match v with
      | .bool true => scopedBlockD d env env tb
      | .bool false => scopedBlockD d env env eb
      | v => failWith s!"an if on {v.describe}") := rfl
  rw [e, runM_bind_ok _ _ q _ () _ (runM_tick_wf q s0 t ht), runM_bind_ok _ _ q _ _ _ hc]

theorem exec_return (d : Nat) (env : Env) (e : Expr) (q : Program) (s s1 : EvalState) (x : Val)
    (h : runM (evalExprD d env e) q s = .ok (x, s1)) :
    runM (execStmtD (d + 1) env (.return_ e)) q s = .ok (.ret x, s1) := by
  have e' : execStmtD (d + 1) env (.return_ e) = (evalExprD d env e >>= fun x => pure (Flow.ret x)) := rfl
  rw [e', runM_bind_ok _ _ q s x s1 h]
  rfl

theorem exec_continue (d : Nat) (env : Env) (q : Program) (s : EvalState) :
    runM (execStmtD (d + 1) env .continue_) q s = .ok (.cont env, s) := rfl

theorem exec_let (d : Nat) (n : String) (ty : Ty) (env : Env) (e : Expr) (q : Program)
    (s0 : EvalState) (t : Nat) (ht : 1 ≤ t) (x : Val)
    (hc : runM (evalExprD d env e) q (wf s0 (t - 1)) = .ok (x, wf s0 (t - 1))) :
    runM (execStmtD (d + 1) env (.let_ n ty e)) q (wf s0 t) =
      .ok (.next ((n, coerce ty x) :: env), wf s0 (t - 1)) := by
  have e' : execStmtD (d + 1) env (.let_ n ty e) = (tick >>= fun _ => evalExprD d env e >>= fun x =>
      pure (Flow.next ((n, coerce ty x) :: env))) := rfl
  rw [e', runM_bind_ok _ _ q _ () _ (runM_tick_wf q s0 t ht), runM_bind_ok _ _ q _ _ _ hc]
  rfl

theorem exec_var (d : Nat) (n : String) (ty : Ty) (env : Env) (e : Expr) (q : Program)
    (s0 : EvalState) (t : Nat) (ht : 1 ≤ t) (x : Val)
    (hc : runM (evalExprD d env e) q (wf s0 (t - 1)) = .ok (x, wf s0 (t - 1))) :
    runM (execStmtD (d + 1) env (.var_ n ty e)) q (wf s0 t) =
      .ok (.next ((n, coerce ty x) :: env), wf s0 (t - 1)) := by
  have e' : execStmtD (d + 1) env (.var_ n ty e) = (tick >>= fun _ => evalExprD d env e >>= fun x =>
      pure (Flow.next ((n, coerce ty x) :: env))) := rfl
  rw [e', runM_bind_ok _ _ q _ () _ (runM_tick_wf q s0 t ht), runM_bind_ok _ _ q _ _ _ hc]
  rfl

theorem assignGo_nil (n : String) (v : Val) : assignVar.go n v [] = [] := rfl

theorem assignGo_cons (n : String) (v : Val) (k : String) (w : Val) (rest : Env) :
    assignVar.go n v ((k, w) :: rest) =
      if k == n then (k, v) :: rest else (k, w) :: assignVar.go n v rest := rfl

theorem assignGo_keys (n : String) (v : Val) (env : Env) :
    (assignVar.go n v env).map (·.1) = env.map (·.1) := by
  induction env with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨k, w⟩ := b
    rw [assignGo_cons]
    split <;> simp [ih]

theorem assignGo_length (n : String) (v : Val) (env : Env) :
    (assignVar.go n v env).length = env.length := by
  have := congrArg List.length (assignGo_keys n v env)
  simpa using this

/-- The environment after the assignments, in order. -/
def assignAll (env : Env) (vs : List (String × Val)) : Env :=
  vs.foldl (fun e nv => assignVar.go nv.1 nv.2 e) env

theorem any_of_mem (env : Env) (n : String) (h : n ∈ env.map (·.1)) :
    env.any (·.1 == n) = true := by
  simp only [List.any_eq_true, beq_iff_eq]
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
  exact ⟨b, hb, rfl⟩

theorem runM_assignVar (env : Env) (n : String) (v : Val) (q : Program) (s : EvalState)
    (h : n ∈ env.map (·.1)) :
    runM (assignVar env n v) q s = .ok (assignVar.go n v env, s) := by
  unfold assignVar
  simp [any_of_mem env n h]
  rfl

theorem runM_foldlM_assign (q : Program) (s : EvalState) :
    ∀ (vs : List (String × Val)) (env : Env), (∀ nv ∈ vs, nv.1 ∈ env.map (·.1)) →
    runM (vs.foldlM (fun env nv => assignVar env nv.1 nv.2) env) q s = .ok (assignAll env vs, s) := by
  intro vs
  induction vs with
  | nil => intro env _; rfl
  | cons nv rest ih =>
    intro env hall
    rw [List.foldlM_cons]
    have h1 := runM_assignVar env nv.1 nv.2 q s (hall nv (by simp))
    rw [runM_bind_ok _ _ q s _ s h1]
    have := ih (assignVar.go nv.1 nv.2 env) (by
      intro nv' hnv'
      rw [assignGo_keys]
      exact hall nv' (by simp [hnv']))
    exact this


theorem exec_assign (d : Nat) (env : Env) (ts : List (String × Expr)) (q : Program)
    (s0 : EvalState) (t : Nat) (ht : 1 ≤ t) (vs : List (String × Val))
    (hmap : runM (ts.mapM fun (n, e) => do pure (n, ← evalExprD d env e)) q (wf s0 (t - 1)) =
      .ok (vs, wf s0 (t - 1)))
    (hn : ∀ nv ∈ vs, nv.1 ∈ env.map (·.1)) :
    runM (execStmtD (d + 1) env (.assign ts)) q (wf s0 t) =
      .ok (.next (assignAll env vs), wf s0 (t - 1)) := by
  have e : execStmtD (d + 1) env (.assign ts) = (tick >>= fun _ =>
      (ts.mapM fun (n, e) => do pure (n, ← evalExprD d env e)) >>= fun vs =>
      (vs.foldlM (fun env (n, v) => assignVar env n v) env) >>= fun env' =>
      pure (Flow.next env')) := rfl
  rw [e, runM_bind_ok _ _ q _ () _ (runM_tick_wf q s0 t ht), runM_bind_ok _ _ q _ _ _ hmap,
    runM_bind_ok _ _ q _ _ _ (runM_foldlM_assign q (wf s0 (t - 1)) vs env hn)]
  rfl

theorem mapM_pairs (d : Nat) (env : Env) (q : Program) :
    ∀ (es : List Expr) (names : List String) (xs : List Val) (s s' : EvalState),
    es.length = names.length →
    runM (es.mapM (evalExprD d env)) q s = .ok (xs, s') →
    runM ((names.zip es).mapM fun (n, e) => do pure (n, ← evalExprD d env e)) q s =
      .ok (names.zip xs, s') := by
  intro es
  induction es with
  | nil =>
    intro names xs s s' hl h
    have : names = [] := by simpa using hl.symm
    subst this
    rw [List.mapM_nil] at h
    simp only [runM_pure] at h
    cases h
    rfl
  | cons e es ih =>
    intro names xs s s' hl h
    cases names with
    | nil => simp at hl
    | cons n names =>
      obtain ⟨b, bs, s1, h1, h2, rfl⟩ := runM_mapM_cons_inv _ _ _ q s xs s' h
      simp only [List.zip_cons_cons]
      have h1' : runM (do pure (n, ← evalExprD d env e) : EvalM (String × Val)) q s = .ok ((n, b), s1) := by
        have : (do pure (n, ← evalExprD d env e) : EvalM (String × Val)) =
            (evalExprD d env e >>= fun x => pure (n, x)) := rfl
        rw [this, runM_bind_ok _ _ q s b s1 h1]
        rfl
      exact runM_mapM_cons_ok _ (n, e) _ q s s1 s' _ _ h1' (ih names bs s1 s' (by simpa using hl) h2)

end Correctness.Passes
