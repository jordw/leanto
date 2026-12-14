import Correctness.Eval.Fuel
import Correctness.Eval.Strict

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
      by_cases hst : Strict op as
      · rw [eval_prim_strict _ _ _ _ hst, eval_prim_strict _ _ _ _ hst,
          mapM_congr as (evalExprD d E) (evalExprD d E') (fun a ha => ih a E E' (has a ha) hl)]
      · unfold Strict at hst
        obtain ⟨hop, hlen⟩ := Classical.not_not.mp hst
        rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, as⟩⟩⟩ <;> simp at hlen
        have ha := ih a E E' (has a (by simp)) hl
        have hb := ih b E E' (has b (by simp)) hl
        rcases hop with rfl | rfl <;> simp only [evalExprD, ha, hb]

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
      by_cases hst : Strict op as
      · have hst' : Strict op (renameExprs r as) := by
          unfold Strict at hst ⊢; rw [renameExprs_eq, List.length_map]; exact hst
        simp only [renameExpr]
        rw [eval_prim_strict _ _ _ _ hst', eval_prim_strict _ _ _ _ hst, renameExprs_eq, mapM_map']
        rw [mapM_congr as _ (evalExprD d E) (fun a ha => ih a E E' (has a ha) hl)]
      · unfold Strict at hst
        obtain ⟨hop, hlen⟩ := Classical.not_not.mp hst
        rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, as⟩⟩⟩ <;> simp at hlen
        have ha := ih a E E' (has a (by simp)) hl
        have hb := ih b E E' (has b (by simp)) hl
        rcases hop with rfl | rfl <;> simp only [renameExpr, renameExprs_eq, List.map, evalExprD, ha, hb]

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


/-! ## Building denotations -/

theorem PEL_nil (lay : Layouts) (E : Env) : PEL lay E [] [] :=
  ⟨0, fun d _ q s _ => by rw [List.mapM_nil]; rfl⟩

theorem PEL_cons (lay : Layouts) (E : Env) (e : Expr) (es : List Expr) (x : Val) (xs : List Val)
    (hx : PE lay E e x) (hxs : PEL lay E es xs) : PEL lay E (e :: es) (x :: xs) := by
  obtain ⟨D1, h1⟩ := hx
  obtain ⟨D2, h2⟩ := hxs
  refine ⟨max D1 D2, fun d hd q s hq => ?_⟩
  exact runM_mapM_cons_ok _ e es q s s s x xs (h1 d (Nat.le_trans (Nat.le_max_left _ _) hd) q s hq)
    (h2 d (Nat.le_trans (Nat.le_max_right _ _) hd) q s hq)

theorem PE_lit (lay : Layouts) (E : Env) (l : Lit) : PE lay E (.lit l) (litVal l) :=
  ⟨1, fun d hd q s _ => by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rfl⟩

theorem PE_prim_arms (lay : Layouts) (E : Env) (op : Prim) (as : List Expr) (xs : List Val) (x : Val)
    (hargs : PEL lay E as xs) (harm : ∀ ap, evalPrimArms ap op xs = pure x) (hst : Strict op as) :
    PE lay E (.prim op as) x := by
  obtain ⟨D, hD⟩ := hargs
  refine ⟨D + 1, fun d hd q s hq => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have e := eval_prim_strict d' E op as hst
  rw [e, runM_bind_ok _ _ q s xs s (hD d' (by omega) q s hq)]
  exact runM_evalPrim_pure _ _ _ _ (harm _) q s


/-! ## A calculus of runs

`Runs lay X T r`: the action `X d` returns `r` and spends exactly `T` units of fuel, from every
state with at least `T`, in every program of the layouts `lay`, at every depth from some
depth on. Each evaluator rule is a lemma that composes two such facts. -/

def Runs {α : Type} (lay : Layouts) (X : Nat → EvalM α) (T : Nat) (r : α) : Prop :=
  ∃ D, ∀ d, D ≤ d → ∀ (q : Program) (s0 : EvalState) (t : Nat), q.layouts = lay → T ≤ t →
    runM (X d) q (wf s0 t) = .ok (r, wf s0 (t - T))

theorem runs_pe (lay : Layouts) (E : Env) (e : Expr) (x : Val) (h : PE lay E e x) :
    Runs lay (fun d => evalExprD d E e) 0 x := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D, fun d hd q s0 t hq _ => by simpa using hD d hd q (wf s0 t) hq⟩

theorem runs_cons_next (lay : Layouts) (env env' : Env) (st : Stmt) (rest : List Stmt)
    (T1 T2 : Nat) (r : Flow)
    (h1 : Runs lay (fun d => execStmtD d env st) T1 (.next env'))
    (h2 : Runs lay (fun d => execBlockD d env' rest) T2 r) :
    Runs lay (fun d => execBlockD d env (st :: rest)) (T1 + T2) r := by
  obtain ⟨D1, hD1⟩ := h1
  obtain ⟨D2, hD2⟩ := h2
  refine ⟨max D1 D2 + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have a := hD1 d' (by omega) q s0 t hq (by omega)
  have b := hD2 d' (by omega) q s0 (t - T1) hq (by omega)
  have : t - (T1 + T2) = t - T1 - T2 := by omega
  rw [this]
  exact exec_cons_next d' env env' st rest q _ _ _ a b

theorem runs_cons_stop (lay : Layouts) (env : Env) (st : Stmt) (rest : List Stmt) (T : Nat)
    (fl : Flow) (hn : ∀ e, fl ≠ .next e) (h : Runs lay (fun d => execStmtD d env st) T fl) :
    Runs lay (fun d => execBlockD d env (st :: rest)) T fl := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  exact exec_cons_stop d' env st rest q _ _ fl hn (hD d' (by omega) q s0 t hq ht)

theorem runs_nil (lay : Layouts) (env : Env) : Runs lay (fun d => execBlockD d env []) 0 (.next env) :=
  ⟨0, fun d _ q s0 t _ _ => by simpa using exec_nil d env q (wf s0 t)⟩

theorem runs_scoped (lay : Layouts) (outer inner : Env) (b : List Stmt) (T : Nat) (fl : Flow)
    (h : Runs lay (fun d => execBlockD d inner b) T fl) :
    Runs lay (fun d => scopedBlockD d outer inner b) T (trimFlow outer fl) := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  exact scoped_ok d' outer inner b q _ _ fl (hD d' (by omega) q s0 t hq ht)

theorem runs_if_true (lay : Layouts) (env : Env) (c : Expr) (tb eb : List Stmt) (T : Nat) (r : Flow)
    (hc : PE lay env c (.bool true))
    (h : Runs lay (fun d => scopedBlockD d env env tb) T r) :
    Runs lay (fun d => execStmtD d env (.if_ c tb eb)) (T + 1) r := by
  obtain ⟨D1, hD1⟩ := hc
  obtain ⟨D, hD⟩ := h
  refine ⟨max D1 D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [exec_if_true d' env c tb eb q s0 t (by omega) (by
    simpa using hD1 d' (by omega) q (wf s0 (t - 1)) hq)]
  have := hD d' (by omega) q s0 (t - 1) hq (by omega)
  rw [this]
  have : t - (T + 1) = t - 1 - T := by omega
  rw [this]

theorem runs_if_false (lay : Layouts) (env : Env) (c : Expr) (tb eb : List Stmt) (T : Nat) (r : Flow)
    (hc : PE lay env c (.bool false))
    (h : Runs lay (fun d => scopedBlockD d env env eb) T r) :
    Runs lay (fun d => execStmtD d env (.if_ c tb eb)) (T + 1) r := by
  obtain ⟨D1, hD1⟩ := hc
  obtain ⟨D, hD⟩ := h
  refine ⟨max D1 D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [exec_if_false d' env c tb eb q s0 t (by omega) (by
    simpa using hD1 d' (by omega) q (wf s0 (t - 1)) hq)]
  have := hD d' (by omega) q s0 (t - 1) hq (by omega)
  rw [this]
  have : t - (T + 1) = t - 1 - T := by omega
  rw [this]

theorem runs_return (lay : Layouts) (env : Env) (e : Expr) (x : Val) (h : PE lay env e x) :
    Runs lay (fun d => execStmtD d env (.return_ e)) 0 (.ret x) := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simpa using exec_return d' env e q (wf s0 t) (wf s0 t) x (hD d' (by omega) q (wf s0 t) hq)

theorem runs_continue (lay : Layouts) (env : Env) :
    Runs lay (fun d => execStmtD d env .continue_) 0 (.cont env) :=
  ⟨1, fun d hd q s0 t _ _ => by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simpa using exec_continue d' env q (wf s0 t)⟩

theorem runs_let (lay : Layouts) (env : Env) (n : String) (ty : Ty) (e : Expr) (x : Val)
    (h : PE lay env e x) :
    Runs lay (fun d => execStmtD d env (.let_ n ty e)) 1 (.next ((n, coerce ty x) :: env)) := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  exact exec_let d' n ty env e q s0 t ht x (by simpa using hD d' (by omega) q (wf s0 (t - 1)) hq)

theorem runs_var (lay : Layouts) (env : Env) (n : String) (ty : Ty) (e : Expr) (x : Val)
    (h : PE lay env e x) :
    Runs lay (fun d => execStmtD d env (.var_ n ty e)) 1 (.next ((n, coerce ty x) :: env)) := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  exact exec_var d' n ty env e q s0 t ht x (by simpa using hD d' (by omega) q (wf s0 (t - 1)) hq)

theorem runs_assign (lay : Layouts) (env : Env) (ts : List (String × Expr)) (vs : List (String × Val))
    (names : List String) (es : List Expr) (xs : List Val)
    (hts : ts = names.zip es) (hl : es.length = names.length) (hvs : vs = names.zip xs)
    (hpel : PEL lay env es xs) (hn : ∀ nv ∈ vs, nv.1 ∈ env.map (·.1)) :
    Runs lay (fun d => execStmtD d env (.assign ts)) 1 (.next (assignAll env vs)) := by
  subst hts hvs
  obtain ⟨D, hD⟩ := hpel
  refine ⟨D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  exact exec_assign d' env _ q s0 t ht _
    (mapM_pairs d' env q es names xs _ _ hl (hD d' (by omega) q _ hq)) hn

theorem runs_loop_stmt (lay : Layouts) (env : Env) (body : List Stmt) (T : Nat) (r : Flow)
    (h : Runs lay (fun d => runLoopD d env body) T r) :
    Runs lay (fun d => execStmtD d env (.loop body)) T r := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  exact hD d' (by omega) q s0 t hq ht

theorem runs_loop_ret (lay : Layouts) (outer : Env) (body : List Stmt) (T : Nat) (v : Val)
    (h : Runs lay (fun d => scopedBlockD d outer outer body) T (.ret v)) :
    Runs lay (fun d => runLoopD d outer body) (1 + T) (.ret v) := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have e : runLoopD (d' + 1) outer body = (tick >>= fun _ => scopedBlockD d' outer outer body >>= fun fl =>
      match fl with
      | .ret v => pure (Flow.ret v)
      | .next e | .cont e => runLoopD d' e body) := rfl
  show runM (runLoopD (d' + 1) outer body) q (wf s0 t) = _
  rw [e, runM_bind_ok _ _ q _ () _ (runM_tick_wf q s0 t (by omega)),
    runM_bind_ok _ _ q _ _ _ (hD d' (by omega) q s0 (t - 1) hq (by omega))]
  have : t - (1 + T) = t - 1 - T := by omega
  rw [this]
  rfl

theorem runs_loop_cont (lay : Layouts) (outer e : Env) (body : List Stmt) (T1 T2 : Nat) (r : Flow)
    (h1 : Runs lay (fun d => scopedBlockD d outer outer body) T1 (.cont e))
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


/-! ## Facts about values -/

theorem coerce_idem (t : Ty) (v : Val) : coerce t (coerce t v) = coerce t v := by
  cases t <;> cases v <;> simp [coerce]

theorem coerce_ne_undef (t : Ty) (v : Val) (h : v ≠ .undef) : coerce t v ≠ .undef := by
  cases t <;> cases v <;> simp [coerce] at h ⊢

theorem SimpleOn.mono {S S' : String → Prop} (h : ∀ n, S n → S' n) :
    ∀ {e : Expr}, SimpleOn S e → SimpleOn S' e
  | _, .var n hn => .var n (h n hn)
  | _, .lit l => .lit l
  | _, .prim op as has => .prim op as (fun a ha => SimpleOn.mono h (has a ha))

/-! ## The unwinding of the frames -/

/-- What the frames do to a call's result `r` (the coerced value): each applies the
continuation, in the environment of its saved `v`; the last result is `out`. -/
def UnwR (L : Lin) (lay : Layouts) : List Val → Val → Val → Prop
  | [], r, out => out = r
  | sv :: S, r, out =>
    ∃ x, x ≠ .undef ∧ PE lay [(L.rv', r), (L.v', sv)] L.K' x ∧
      UnwR L lay S (coerce L.fd.ret x) out

structure Lin.WF (L : Lin) : Prop where
  nodup : L.names.Nodup
  v_mem : L.v ∈ L.names
  tyv_eq : L.fd.params.lookup L.v = some L.tyv
  D_fresh : L.D ∉ L.names
  SK_fresh : L.SK ∉ L.names
  RES_fresh : L.RES ∉ L.names
  rv_fresh : L.rv ∉ L.names
  distinct : [L.D, L.SK, L.RES, L.v', L.rv'].Nodup
  simpC : SimpleOn (· ∈ L.names) L.c
  simpB : SimpleOn (· ∈ L.names) L.b
  simpArgs : ∀ a ∈ L.args, SimpleOn (· ∈ L.names) a
  simpPP : ∀ a ∈ L.pre ++ L.post, SimpleOn (· = L.v) a
  arity : L.args.length = L.names.length

theorem PE_nat_eq_D (L : Lin) (lay : Layouts) (E : Env) (k : Nat) (hD : E.lookup L.D = some (.nat k)) :
    PE lay E (.prim .nat_eq [.var L.D, Lin.lit0]) (.bool (decide (k = 0))) := by
  refine PE_prim_arms lay E _ _ [.nat k, .nat 0] _ ?_ (fun ap => arms_nat_eq ap k 0) (by simp [Strict])
  exact PEL_cons _ _ _ _ _ _ (PE_var lay E _ _ hD (by simp))
    (PEL_cons _ _ _ _ _ _ (PE_lit lay E (.nat 0)) (PEL_nil _ _))

theorem lookup_ne (n k : String) (h : n ≠ k) (v : Val) (rest : Env) :
    List.lookup n ((k, v) :: rest) = List.lookup n rest := by
  simp [List.lookup, beq_false_of_ne h]

theorem lookup_eq (n : String) (v : Val) (rest : Env) :
    List.lookup n ((n, v) :: rest) = some v := by
  simp [List.lookup]

theorem Lin.WF.ne (L : Lin) (hw : L.WF) :
    L.D ≠ L.SK ∧ L.D ≠ L.RES ∧ L.D ≠ L.v' ∧ L.D ≠ L.rv' ∧ L.SK ≠ L.RES ∧ L.SK ≠ L.v' ∧
    L.SK ≠ L.rv' ∧ L.RES ≠ L.v' ∧ L.RES ≠ L.rv' ∧ L.v' ≠ L.rv' := by
  have := hw.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at this
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10, _⟩ := this
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem SimpleOn_rename (S : String → Prop) (r : String → String) :
    ∀ {e : Expr}, SimpleOn S e → SimpleOn (fun n => ∃ m, S m ∧ r m = n) (renameExpr r e)
  | _, .var n hn => by
    simp only [renameExpr]
    exact .var _ ⟨n, hn, rfl⟩
  | _, .lit l => by
    simp only [renameExpr]
    exact .lit l
  | _, .prim op as has => by
    simp only [renameExpr, renameExprs_eq]
    refine .prim _ _ (fun a ha => ?_)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact SimpleOn_rename S r (has b hb)

theorem Lin.e'_simple (L : Lin) (hw : L.WF) : SimpleOn (fun n => n = L.v ∨ n = L.rv) L.e' := by
  refine .prim _ _ (fun a ha => ?_)
  rcases List.mem_append.mp ha with h | h
  · exact (hw.simpPP a (List.mem_append.mpr (Or.inl h))).mono (fun n hn => Or.inl hn)
  · rcases List.mem_cons.mp h with rfl | h
    · exact .var _ (Or.inr rfl)
    · exact (hw.simpPP a (List.mem_append.mpr (Or.inr h))).mono (fun n hn => Or.inl hn)

theorem Lin.K'_simple (L : Lin) (hw : L.WF) : SimpleOn (fun n => n = L.rv' ∨ n = L.v') L.K' := by
  have hrv : L.rv ≠ L.v := fun h => hw.rv_fresh (h ▸ hw.v_mem)
  refine (SimpleOn_rename _ L.rn (L.e'_simple hw)).mono ?_
  rintro n ⟨m, hm | hm, rfl⟩
  · right; simp [Lin.rn, hm]
  · left; simp [Lin.rn, hm, hrv]

theorem pe_D_pred (L : Lin) (lay : Layouts) (E : Env) (k : Nat)
    (h : E.lookup L.D = some (.nat (k + 1))) :
    PE lay E (.prim .nat_sub [.var L.D, Lin.lit1]) (.nat k) := by
  refine PE_prim_arms lay E _ _ [.nat (k + 1), .nat 1] _ ?_ (fun ap => by rw [arms_nat_sub]; simp) (by simp [Strict])
  exact PEL_cons _ _ _ _ _ _ (PE_var lay E _ _ h (by simp))
    (PEL_cons _ _ _ _ _ _ (PE_lit lay E (.nat 1)) (PEL_nil _ _))

theorem pe_D_succ (L : Lin) (lay : Layouts) (E : Env) (k : Nat)
    (h : E.lookup L.D = some (.nat k)) :
    PE lay E (.prim .nat_add [.var L.D, Lin.lit1]) (.nat (k + 1)) := by
  refine PE_prim_arms lay E _ _ [.nat k, .nat 1] _ ?_ (fun ap => arms_nat_add ap k 1) (by simp [Strict])
  exact PEL_cons _ _ _ _ _ _ (PE_var lay E _ _ h (by simp))
    (PEL_cons _ _ _ _ _ _ (PE_lit lay E (.nat 1)) (PEL_nil _ _))

theorem pe_top (L : Lin) (lay : Layouts) (E : Env) (sv : Val) (S0 : List Val)
    (h : E.lookup L.SK = some (.list (sv :: S0))) :
    PE lay E (.prim .stack_top [.var L.SK]) sv := by
  refine PE_prim_arms lay E _ _ [.list (sv :: S0)] _ ?_ (fun ap => arms_stack_top ap sv S0) (by simp [Strict])
  exact PEL_cons _ _ _ _ _ _ (PE_var lay E _ _ h (by simp)) (PEL_nil _ _)

theorem pe_pop (L : Lin) (lay : Layouts) (E : Env) (sv : Val) (S0 : List Val)
    (h : E.lookup L.SK = some (.list (sv :: S0))) :
    PE lay E (.prim .stack_pop [.var L.SK]) (.list S0) := by
  refine PE_prim_arms lay E _ _ [.list (sv :: S0)] _ ?_ (fun ap => arms_stack_pop ap sv S0) (by simp [Strict])
  exact PEL_cons _ _ _ _ _ _ (PE_var lay E _ _ h (by simp)) (PEL_nil _ _)

theorem pe_push (L : Lin) (lay : Layouts) (E : Env) (sv : Val) (S : List Val)
    (h : E.lookup L.SK = some (.list S)) (hv : E.lookup L.v = some sv) (hsv : sv ≠ .undef) :
    PE lay E (.prim .stack_push [.var L.SK, .var L.v]) (.list (sv :: S)) := by
  refine PE_prim_arms lay E _ _ [.list S, sv] _ ?_ (fun ap => arms_stack_push ap S sv) (by simp [Strict])
  exact PEL_cons _ _ _ _ _ _ (PE_var lay E _ _ h (by simp))
    (PEL_cons _ _ _ _ _ _ (PE_var lay E _ _ hv hsv) (PEL_nil _ _))

/-- One round of the unwinding loop, from the frame `sv`. -/
theorem unwind_step (L : Lin) (lay : Layouts) (hw : L.WF) (P : Env) (sv w x : Val) (S0 : List Val)
    (hw0 : w ≠ .undef) (hsv : coerce L.tyv sv = sv) (hx : x ≠ .undef)
    (hK : PE lay [(L.rv', coerce L.fd.ret w), (L.v', sv)] L.K' x) :
    Runs lay (fun d => scopedBlockD d ((L.RES, w) :: L.menv (sv :: S0) P)
        ((L.RES, w) :: L.menv (sv :: S0) P) L.unwindBody) 6
      (.cont ((L.RES, x) :: L.menv S0 P)) := by
  obtain ⟨hDS, hDR, hDv, hDrv, hSR, hSv, hSrv, hRv, hRrv, hvrv⟩ := hw.ne
  have hSD : L.SK ≠ L.D := hDS.symm
  -- the environments along the round
  let E0 : Env := (L.RES, w) :: L.menv (sv :: S0) P
  let E1 : Env := (L.RES, w) :: (L.D, .nat S0.length) :: (L.SK, .list (sv :: S0)) :: P
  let E2 : Env := (L.v', sv) :: E1
  let E3 : Env := (L.v', sv) :: (L.RES, w) :: (L.D, .nat S0.length) :: (L.SK, .list S0) :: P
  let E4 : Env := (L.rv', coerce L.fd.ret w) :: E3
  let E5 : Env := (L.rv', coerce L.fd.ret w) :: (L.v', sv) :: (L.RES, x) :: (L.D, .nat S0.length) ::
    (L.SK, .list S0) :: P
  -- the condition is false: the depth is a successor
  have hcond : PE lay E0 (.prim .nat_eq [.var L.D, Lin.lit0]) (.bool false) := by
    have := PE_nat_eq_D L lay E0 (S0.length + 1) (by
      simp only [E0, Lin.menv, lookup_ne _ _ hDR, lookup_eq, List.length_cons])
    simpa using this
  -- 1. the depth goes down
  have s1 : Runs lay (fun d => execStmtD d E0 (.assign [(L.D, .prim .nat_sub [.var L.D, Lin.lit1])])) 1
      (.next E1) := by
    have hA : assignAll E0 [(L.D, .nat S0.length)] = E1 := by
      simp [assignAll, E0, E1, Lin.menv, assignGo_cons, beq_false_of_ne hDR, beq_false_of_ne hDR.symm]
    have := runs_assign lay E0 _ [(L.D, .nat S0.length)] [L.D] [.prim .nat_sub [.var L.D, Lin.lit1]]
      [.nat S0.length] rfl rfl rfl
      (PEL_cons _ _ _ _ _ _ (pe_D_pred L lay E0 S0.length (by
        simp only [E0, Lin.menv, lookup_ne _ _ hDR, lookup_eq, List.length_cons])) (PEL_nil _ _))
      (by intro nv hnv; simp at hnv; subst hnv; simp [E0, Lin.menv])
    rwa [hA] at this
  -- 2. the frame's saved value
  have s2 : Runs lay (fun d => execStmtD d E1 (.let_ L.v' L.tyv (.prim .stack_top [.var L.SK]))) 1
      (.next E2) := by
    have := runs_let lay E1 L.v' L.tyv _ sv (pe_top L lay E1 sv S0 (by
      simp only [E1, lookup_ne _ _ hSR, lookup_ne _ _ hSD, lookup_eq]))
    rwa [hsv] at this
  -- 3. the frame is popped
  have s3 : Runs lay (fun d => execStmtD d E2 (.assign [(L.SK, .prim .stack_pop [.var L.SK])])) 1
      (.next E3) := by
    have hA : assignAll E2 [(L.SK, .list S0)] = E3 := by
      simp [assignAll, E2, E1, E3, assignGo_cons, hSv, hSv.symm, hSR, hSR.symm, hSD, hSD.symm]
    have := runs_assign lay E2 _ [(L.SK, .list S0)] [L.SK] [.prim .stack_pop [.var L.SK]]
      [.list S0] rfl rfl rfl
      (PEL_cons _ _ _ _ _ _ (pe_pop L lay E2 sv S0 (by
        simp only [E2, E1, lookup_ne _ _ hSv, lookup_ne _ _ hSR, lookup_ne _ _ hSD, lookup_eq]))
        (PEL_nil _ _))
      (by intro nv hnv; simp at hnv; subst hnv; simp [E2, E1])
    rwa [hA] at this
  -- 4. the result's copy
  have s4 : Runs lay (fun d => execStmtD d E3 (.let_ L.rv' L.fd.ret (.var L.RES))) 1
      (.next E4) :=
    runs_let lay E3 L.rv' L.fd.ret _ w (PE_var lay E3 _ _ (by
      simp only [E3, lookup_ne _ _ hRv, lookup_eq]) hw0)
  -- 5. the continuation's value
  have hK' : PE lay E4 L.K' x := by
    refine PE_cong lay _ _ _ _ _ (L.K'_simple hw) ?_ hK
    intro n hn
    rcases hn with rfl | rfl
    · simp only [E4, lookup_eq]
    · simp only [E4, E3, lookup_ne _ _ hvrv, lookup_eq]
  have s5 : Runs lay (fun d => execStmtD d E4 (.assign [(L.RES, L.K')])) 1 (.next E5) := by
    have hA : assignAll E4 [(L.RES, x)] = E5 := by
      simp [assignAll, E4, E3, E5, assignGo_cons, hRrv, hRrv.symm, hRv, hRv.symm]
    have := runs_assign lay E4 _ [(L.RES, x)] [L.RES] [L.K'] [x] rfl rfl rfl
      (PEL_cons _ _ _ _ _ _ hK' (PEL_nil _ _))
      (by intro nv hnv; simp at hnv; subst hnv; simp [E4, E3])
    rwa [hA] at this
  -- the round
  have b6 : Runs lay (fun d => execBlockD d E5 [.continue_]) 0 (.cont E5) :=
    runs_cons_stop lay E5 .continue_ [] 0 _ (by intro e h; cases h) (runs_continue lay E5)
  have b5 := runs_cons_next lay E4 E5 (.assign [(L.RES, L.K')]) [.continue_] 1 0 _ s5 b6
  have b4 := runs_cons_next lay E3 E4 (.let_ L.rv' L.fd.ret (.var L.RES)) _ 1 _ _ s4 b5
  have b3 := runs_cons_next lay E2 E3 (.assign [(L.SK, .prim .stack_pop [.var L.SK])]) _ 1 _ _ s3 b4
  have b2 := runs_cons_next lay E1 E2 (.let_ L.v' L.tyv (.prim .stack_top [.var L.SK])) _ 1 _ _ s2 b3
  have b1 := runs_cons_next lay E0 E1 (.assign [(L.D, .prim .nat_sub [.var L.D, Lin.lit1])]) _ 1 _ _ s1 b2
  have hlen : E5.length - E0.length = 2 := by
    simp only [E5, E0, Lin.menv, List.length_cons]; omega
  have hX : trimFlow E0 (.cont E5) = .cont ((L.RES, x) :: L.menv S0 P) := by
    simp only [trimFlow, hlen]
    rfl
  have hel := runs_scoped lay E0 E0 _ _ _ b1
  rw [hX] at hel
  have hif := runs_if_false lay E0 (.prim .nat_eq [.var L.D, Lin.lit0]) [.return_ (.var L.RES)] _ _ _ hcond hel
  have hb := runs_cons_stop lay E0 (.if_ (.prim .nat_eq [.var L.D, Lin.lit0]) [.return_ (.var L.RES)]
    [.assign [(L.D, .prim .nat_sub [.var L.D, Lin.lit1])],
     .let_ L.v' L.tyv (.prim .stack_top [.var L.SK]),
     .assign [(L.SK, .prim .stack_pop [.var L.SK])],
     .let_ L.rv' L.fd.ret (.var L.RES),
     .assign [(L.RES, L.K')],
     .continue_]) [] _ _ (by intro e h; cases h) hif
  have hs := runs_scoped lay E0 E0 _ _ _ hb
  have hlen2 : ((L.RES, x) :: L.menv S0 P).length - E0.length = 0 := by
    simp only [E0, Lin.menv, List.length_cons]; omega
  have hY : trimFlow E0 (.cont ((L.RES, x) :: L.menv S0 P)) = .cont ((L.RES, x) :: L.menv S0 P) := by
    simp only [trimFlow, hlen2]
    rfl
  rw [hY] at hs
  exact hs


/-- The unwinding loop, run over the frames `S`: it ends with the result of applying the
continuations (`UnwR`). -/
theorem unwind_runs (L : Lin) (lay : Layouts) (hw : L.WF) (P : Env) :
    ∀ (S : List Val) (w out : Val), w ≠ .undef → (∀ sv ∈ S, coerce L.tyv sv = sv) →
    UnwR L lay S (coerce L.fd.ret w) out →
    ∃ w2, coerce L.fd.ret w2 = out ∧ ∃ T,
      Runs lay (fun d => runLoopD d ((L.RES, w) :: L.menv S P) L.unwindBody) T (.ret w2) := by
  obtain ⟨hDS, hDR, hDv, hDrv, hSR, hSv, hSrv, hRv, hRrv, hvrv⟩ := hw.ne
  intro S
  induction S with
  | nil =>
    intro w out hw0 _ hU
    refine ⟨w, hU.symm, 2, ?_⟩
    let E0 : Env := (L.RES, w) :: L.menv [] P
    have hcond : PE lay E0 (.prim .nat_eq [.var L.D, Lin.lit0]) (.bool true) := by
      have := PE_nat_eq_D L lay E0 0 (by simp only [E0, Lin.menv, lookup_ne _ _ hDR, lookup_eq, List.length_nil])
      simpa using this
    have hret : Runs lay (fun d => execBlockD d E0 [.return_ (.var L.RES)]) 0 (.ret w) :=
      runs_cons_stop lay E0 _ [] 0 _ (by intro e h; cases h)
        (runs_return lay E0 _ w (PE_var lay E0 _ _ (by simp only [E0, lookup_eq]) hw0))
    have hs1 := runs_scoped lay E0 E0 _ _ _ hret
    have hif := runs_if_true lay E0 (.prim .nat_eq [.var L.D, Lin.lit0]) [.return_ (.var L.RES)]
      [.assign [(L.D, .prim .nat_sub [.var L.D, Lin.lit1])],
       .let_ L.v' L.tyv (.prim .stack_top [.var L.SK]),
       .assign [(L.SK, .prim .stack_pop [.var L.SK])],
       .let_ L.rv' L.fd.ret (.var L.RES),
       .assign [(L.RES, L.K')],
       .continue_] _ _ hcond hs1
    have hb := runs_cons_stop lay E0 (.if_ (.prim .nat_eq [.var L.D, Lin.lit0]) [.return_ (.var L.RES)]
      [.assign [(L.D, .prim .nat_sub [.var L.D, Lin.lit1])],
       .let_ L.v' L.tyv (.prim .stack_top [.var L.SK]),
       .assign [(L.SK, .prim .stack_pop [.var L.SK])],
       .let_ L.rv' L.fd.ret (.var L.RES),
       .assign [(L.RES, L.K')],
       .continue_]) [] _ _ (by intro e h; cases h) hif
    have hs2 := runs_scoped lay E0 E0 _ _ _ hb
    exact runs_loop_ret lay E0 L.unwindBody _ w hs2
  | cons sv S0 ih =>
    intro w out hw0 hS hU
    obtain ⟨x, hx, hK, hrest⟩ := hU
    have hsv : coerce L.tyv sv = sv := hS sv (by simp)
    obtain ⟨w2, hw2, T2, hT2⟩ := ih x out hx (fun a ha => hS a (by simp [ha])) hrest
    refine ⟨w2, hw2, 1 + 6 + T2, ?_⟩
    exact runs_loop_cont lay _ _ L.unwindBody 6 T2 _ (unwind_step L lay hw P sv w x S0 hw0 hsv hx hK) hT2


/-! ## The recursion, as a relation, and the machine over it -/

theorem PEL_cong (lay : Layouts) (S : String → Prop) (E E' : Env) (es : List Expr) (xs : List Val)
    (hs : ∀ a ∈ es, SimpleOn S a) (hl : ∀ n, S n → E.lookup n = E'.lookup n) (h : PEL lay E es xs) :
    PEL lay E' es xs := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D, fun d hd q s hq => ?_⟩
  rw [← mapM_congr es (evalExprD d E) (evalExprD d E') (fun a ha => eval_cong S d a E E' (hs a ha) hl)]
  exact hD d hd q s hq

theorem bindParams_keys : ∀ (ps : List (String × Ty)) (as : List Val), as.length = ps.length →
    (bindParams ps as).map (·.1) = ps.map (·.1)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (n, t) :: ps, a :: as, h => by
    have := bindParams_keys ps as (by simpa using h)
    simp only [bindParams, List.zip_cons_cons, List.map_cons] at this ⊢
    rw [this]

theorem assignGo_append (n : String) (v : Val) : ∀ (X l : Env), n ∉ X.map (·.1) →
    assignVar.go n v (X ++ l) = X ++ assignVar.go n v l
  | [], l, _ => rfl
  | (k, w) :: X, l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.cons_append, assignGo_cons]
    have : (k == n) = false := beq_false_of_ne (Ne.symm h.1)
    simp only [this]
    rw [assignGo_append n v X l h.2]
    rfl

theorem assignAll_zip : ∀ (names : List String) (as' : List Val) (X Q : Env),
    names.Nodup → (∀ n ∈ names, n ∉ X.map (·.1)) → Q.map (·.1) = names → as'.length = names.length →
    assignAll (X ++ Q) (names.zip as') = X ++ names.zip as' := by
  intro names
  induction names with
  | nil =>
    intro as' X Q _ _ hQ hl
    have : as' = [] := by simpa using hl
    subst this
    have : Q = [] := by simpa using hQ
    subst this
    simp [assignAll]
  | cons n ns ih =>
    intro as' X Q hnd hX hQ hl
    cases as' with
    | nil => simp at hl
    | cons a as0 =>
      cases Q with
      | nil => simp at hQ
      | cons q Q0 =>
        obtain ⟨k, q0⟩ := q
        simp only [List.map_cons, List.cons.injEq] at hQ
        obtain ⟨rfl, hQ0⟩ := hQ
        have hnX : k ∉ X.map (·.1) := hX k (by simp)
        have hnd' := List.nodup_cons.mp hnd
        simp only [List.zip_cons_cons, assignAll, List.foldl_cons]
        rw [assignGo_append k a X _ hnX, assignGo_cons]
        simp only [beq_self_eq_true, ite_true]
        have := ih as0 (X ++ [(k, a)]) Q0 hnd'.2 (by
          intro m hm
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
            not_or]
          exact ⟨hX m (by simp [hm]), fun h => hnd'.1 (h ▸ hm)⟩) hQ0 (by simpa using hl)
        simp only [assignAll] at this
        rw [List.append_assoc] at this
        simpa using this


inductive Lin.Spec (L : Lin) (lay : Layouts) : List Val → Val → Prop
  | base (as : List Val) (x : Val) :
      as.length = L.names.length → (∀ a ∈ as, a ≠ .undef) →
      PE lay (bindParams L.fd.params as) L.c (.bool true) →
      PE lay (bindParams L.fd.params as) L.b x → x ≠ .undef →
      Lin.Spec L lay as (coerce L.fd.ret x)
  | step (as as' : List Val) (r' x sv : Val) :
      as.length = L.names.length → (∀ a ∈ as, a ≠ .undef) →
      PE lay (bindParams L.fd.params as) L.c (.bool false) →
      PEL lay (bindParams L.fd.params as) L.args as' →
      as'.length = L.names.length →
      bindParams L.fd.params as' = L.names.zip as' →
      (bindParams L.fd.params as).lookup L.v = some sv → sv ≠ .undef → coerce L.tyv sv = sv →
      Lin.Spec L lay as' r' →
      PE lay [(L.rv, r'), (L.v, sv)] L.e' x → x ≠ .undef →
      Lin.Spec L lay as (coerce L.fd.ret x)

theorem Lin.Spec.ne_undef {L : Lin} {lay : Layouts} {as : List Val} {r : Val}
    (h : L.Spec lay as r) : r ≠ .undef := by
  cases h with
  | base _ x _ _ _ _ hx => exact coerce_ne_undef _ _ hx
  | step as as' r' x sv h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hx => exact coerce_ne_undef _ _ hx

theorem lookup_menv (L : Lin) (hw : L.WF) (n : String) (hn : n ∈ L.names) (S : List Val) (P : Env) :
    (L.menv S P).lookup n = P.lookup n := by
  have h1 : n ≠ L.D := fun h => hw.D_fresh (h ▸ hn)
  have h2 : n ≠ L.SK := fun h => hw.SK_fresh (h ▸ hn)
  simp only [Lin.menv, lookup_ne _ _ h1, lookup_ne _ _ h2]


theorem PE_menv (L : Lin) (hw : L.WF) (lay : Layouts) (e : Expr) (x : Val) (S : List Val) (P : Env)
    (hs : SimpleOn (· ∈ L.names) e) (h : PE lay P e x) : PE lay (L.menv S P) e x :=
  PE_cong lay _ P _ e x hs (fun n hn => (lookup_menv L hw n hn S P).symm) h

/-- A base case of the recursion: the machine computes the value, and the unwinding loop applies
the saved continuations. -/
theorem machine_base (L : Lin) (lay : Layouts) (hw : L.WF) (as : List Val) (x : Val)
    (S : List Val) (out : Val)
    (hc : PE lay (bindParams L.fd.params as) L.c (.bool true))
    (hb : PE lay (bindParams L.fd.params as) L.b x) (hx : x ≠ .undef)
    (hS : ∀ sv ∈ S, coerce L.tyv sv = sv) (hU : UnwR L lay S (coerce L.fd.ret x) out) :
    ∃ w2, coerce L.fd.ret w2 = out ∧ ∃ T,
      Runs lay (fun d => runLoopD d (L.menv S (bindParams L.fd.params as)) L.loopBody) T (.ret w2) := by
  let P := bindParams L.fd.params as
  let E := L.menv S P
  have hxc : coerce L.fd.ret x ≠ .undef := coerce_ne_undef _ _ hx
  obtain ⟨w2, hw2, Tu, hTu⟩ := unwind_runs L lay hw P S (coerce L.fd.ret x) out hxc hS
    (by rw [coerce_idem]; exact hU)
  refine ⟨w2, hw2, 1 + (1 + Tu + 1), ?_⟩
  have hv := runs_var lay E L.RES L.fd.ret L.b x (PE_menv L hw lay _ _ S P hw.simpB hb)
  have hl := runs_cons_stop lay ((L.RES, coerce L.fd.ret x) :: E) (.loop L.unwindBody) [] Tu
    (.ret w2) (by intro e h; cases h) (runs_loop_stmt lay _ _ _ _ hTu)
  have hbase := runs_cons_next lay E _ (.var_ L.RES L.fd.ret L.b) [.loop L.unwindBody] 1 Tu _ hv hl
  have hs1 := runs_scoped lay E E _ _ _ hbase
  simp only [trimFlow] at hs1
  have hif := runs_if_true lay E L.c L.baseCode L.siteCode _ _ (PE_menv L hw lay _ _ S P hw.simpC hc) hs1
  have hb2 := runs_cons_stop lay E (.if_ L.c L.baseCode L.siteCode) [] _ _ (by intro e h; cases h) hif
  have hs2 := runs_scoped lay E E _ _ _ hb2
  simp only [trimFlow] at hs2
  exact runs_loop_ret lay E L.loopBody _ w2 (by exact hs2)


theorem Lin.K'_pe (L : Lin) (hw : L.WF) (lay : Layouts) (r' sv x : Val) (hr' : r' ≠ .undef)
    (hsv : sv ≠ .undef) (hK : PE lay [(L.rv, r'), (L.v, sv)] L.e' x) :
    PE lay [(L.rv', r'), (L.v', sv)] L.K' x := by
  obtain ⟨hDS, hDR, hDv, hDrv, hSR, hSv, hSrv, hRv, hRrv, hvrv⟩ := hw.ne
  have hrv : L.rv ≠ L.v := fun h => hw.rv_fresh (h ▸ hw.v_mem)
  refine PE_ren lay _ L.rn _ _ _ x (L.e'_simple hw) ?_ hK
  intro n hn
  rcases hn with rfl | rfl
  · refine ⟨sv, hsv, ?_, ?_⟩
    · simp only [lookup_ne _ _ (Ne.symm hrv), lookup_eq]
    · simp only [Lin.rn, if_true, lookup_ne _ _ hvrv, lookup_eq]
  · refine ⟨r', hr', ?_, ?_⟩
    · simp only [lookup_eq]
    · simp only [Lin.rn, hrv, if_false, if_true, lookup_eq]

theorem machine_step (L : Lin) (lay : Layouts) (hw : L.WF) (as as' : List Val) (r' x sv : Val)
    (S : List Val) (out : Val)
    (h1 : as.length = L.names.length)
    (hc : PE lay (bindParams L.fd.params as) L.c (.bool false))
    (hargs : PEL lay (bindParams L.fd.params as) L.args as')
    (h5 : as'.length = L.names.length)
    (hfix : bindParams L.fd.params as' = L.names.zip as')
    (hlook : (bindParams L.fd.params as).lookup L.v = some sv) (hsv0 : sv ≠ .undef)
    (hsv : coerce L.tyv sv = sv) (hr' : r' ≠ .undef)
    (hK : PE lay [(L.rv, r'), (L.v, sv)] L.e' x) (hx : x ≠ .undef)
    (hS : ∀ s ∈ S, coerce L.tyv s = s) (hU : UnwR L lay S (coerce L.fd.ret x) out)
    (IH : ∀ (S' : List Val) (out' : Val), (∀ s ∈ S', coerce L.tyv s = s) → UnwR L lay S' r' out' →
      ∃ w2, coerce L.fd.ret w2 = out' ∧ ∃ T,
        Runs lay (fun d => runLoopD d (L.menv S' (bindParams L.fd.params as')) L.loopBody) T (.ret w2)) :
    ∃ w2, coerce L.fd.ret w2 = out ∧ ∃ T,
      Runs lay (fun d => runLoopD d (L.menv S (bindParams L.fd.params as)) L.loopBody) T (.ret w2) := by
  obtain ⟨hDS, hDR, hDv, hDrv, hSR, hSv, hSrv, hRv, hRrv, hvrv⟩ := hw.ne
  have hSD : L.SK ≠ L.D := hDS.symm
  let P := bindParams L.fd.params as
  have hlenN : L.names.length = L.fd.params.length := by simp [Lin.names]
  have hkeys : P.map (·.1) = L.names := by
    simp only [P, Lin.names]
    exact bindParams_keys _ _ (by rw [h1]; exact hlenN)
  have hPlen : P.length = L.names.length := by
    have := congrArg List.length hkeys
    simpa using this
  let E := L.menv S P
  let E1 : Env := (L.D, .nat S.length) :: (L.SK, .list (sv :: S)) :: P
  let E2 := L.menv (sv :: S) P
  let E3 := L.menv (sv :: S) (bindParams L.fd.params as')
  -- the new frame is saved
  have s1 : Runs lay (fun d => execStmtD d E (.assign [(L.SK, .prim .stack_push [.var L.SK, .var L.v])]))
      1 (.next E1) := by
    have hA : assignAll E [(L.SK, .list (sv :: S))] = E1 := by
      simp [assignAll, E, Lin.menv, E1, assignGo_cons, hDS, hSD]
    have hv : E.lookup L.v = some sv := by
      rw [lookup_menv L hw L.v hw.v_mem]; exact hlook
    have := runs_assign lay E _ [(L.SK, .list (sv :: S))] [L.SK]
      [.prim .stack_push [.var L.SK, .var L.v]] [.list (sv :: S)] rfl rfl rfl
      (PEL_cons _ _ _ _ _ _ (pe_push L lay E sv S (by
        simp only [E, Lin.menv, lookup_ne _ _ hSD, lookup_eq]) hv hsv0) (PEL_nil _ _))
      (by intro nv hnv; simp at hnv; subst hnv; simp [E, Lin.menv])
    rwa [hA] at this
  -- the depth goes up
  have s2 : Runs lay (fun d => execStmtD d E1 (.assign [(L.D, .prim .nat_add [.var L.D, Lin.lit1])]))
      1 (.next E2) := by
    have hA : assignAll E1 [(L.D, .nat (S.length + 1))] = E2 := by
      simp [assignAll, E1, E2, Lin.menv, assignGo_cons]
    have := runs_assign lay E1 _ [(L.D, .nat (S.length + 1))] [L.D]
      [.prim .nat_add [.var L.D, Lin.lit1]] [.nat (S.length + 1)] rfl rfl rfl
      (PEL_cons _ _ _ _ _ _ (pe_D_succ L lay E1 S.length (by simp only [E1, lookup_eq])) (PEL_nil _ _))
      (by intro nv hnv; simp at hnv; subst hnv; simp [E1])
    rwa [hA] at this
  -- the arguments become the parameters
  have s3 : Runs lay (fun d => execStmtD d E2 (.assign (L.names.zip L.args))) 1 (.next E3) := by
    have hX : ∀ n ∈ L.names, n ∉ [(L.D, Val.nat (sv :: S).length), (L.SK, Val.list (sv :: S))].map (·.1) := by
      intro n hn
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hw.D_fresh (h ▸ hn), fun h => hw.SK_fresh (h ▸ hn)⟩
    have hA : assignAll E2 (L.names.zip as') = E3 := by
      have := assignAll_zip L.names as' [(L.D, .nat (sv :: S).length), (L.SK, .list (sv :: S))] P
        hw.nodup hX hkeys h5
      simp only [E2, E3, Lin.menv, hfix, List.length_cons]
      simpa using this
    have hpel : PEL lay E2 L.args as' :=
      PEL_cong lay (· ∈ L.names) P E2 _ _ hw.simpArgs
        (fun n hn => (lookup_menv L hw n hn (sv :: S) P).symm) hargs
    have := runs_assign lay E2 _ (L.names.zip as') L.names L.args as' rfl hw.arity rfl hpel (by
      intro nv hnv
      have hm : nv.1 ∈ L.names := (List.of_mem_zip hnv).1
      rw [← hkeys] at hm
      simp only [E2, Lin.menv, List.map_cons, List.mem_cons]
      exact Or.inr (Or.inr hm))
    rwa [hA] at this
  have b4 : Runs lay (fun d => execBlockD d E3 [.continue_]) 0 (.cont E3) :=
    runs_cons_stop lay E3 .continue_ [] 0 _ (by intro e h; cases h) (runs_continue lay E3)
  have b3 := runs_cons_next lay E2 E3 (.assign (L.names.zip L.args)) [.continue_] 1 0 _ s3 b4
  have b2 := runs_cons_next lay E1 E2 (.assign [(L.D, .prim .nat_add [.var L.D, Lin.lit1])]) _ 1 _ _ s2 b3
  have b1 := runs_cons_next lay E E1 (.assign [(L.SK, .prim .stack_push [.var L.SK, .var L.v])]) _ 1 _ _ s1 b2
  have hlen : E3.length - E.length = 0 := by
    have : (bindParams L.fd.params as').length = L.names.length := by
      rw [hfix, List.length_zip, h5, Nat.min_self]
    simp only [E3, E, Lin.menv, List.length_cons, this, hPlen]; omega
  have hel := runs_scoped lay E E _ _ _ b1
  have hT : trimFlow E (.cont E3) = .cont E3 := by simp only [trimFlow, hlen]; rfl
  rw [hT] at hel
  have hif := runs_if_false lay E L.c L.baseCode _ _ _ (PE_menv L hw lay _ _ S P hw.simpC hc) hel
  have hb := runs_cons_stop lay E (.if_ L.c L.baseCode L.siteCode) [] _ _ (by intro e h; cases h) hif
  have hs := runs_scoped lay E E _ _ _ hb
  rw [hT] at hs
  -- the recursion
  have hU' : UnwR L lay (sv :: S) r' out := ⟨x, hx, L.K'_pe hw lay r' sv x hr' hsv0 hK, hU⟩
  obtain ⟨w2, hw2, T2, hT2⟩ := IH (sv :: S) out (by
    intro s hs; rcases List.mem_cons.mp hs with rfl | h
    · exact hsv
    · exact hS s h) hU'
  exact ⟨w2, hw2, 1 + (1 + (1 + (1 + 0) + 1)) + T2, runs_loop_cont lay E E3 L.loopBody _ T2 _ hs hT2⟩


/-- The machine's loop over a derivation of the recursion. -/
theorem machine_runs (L : Lin) (lay : Layouts) (hw : L.WF) :
    ∀ (as : List Val) (r : Val), L.Spec lay as r → ∀ (S : List Val) (out : Val),
    (∀ s ∈ S, coerce L.tyv s = s) → UnwR L lay S r out →
    ∃ w2, coerce L.fd.ret w2 = out ∧ ∃ T,
      Runs lay (fun d => runLoopD d (L.menv S (bindParams L.fd.params as)) L.loopBody) T (.ret w2) := by
  intro as r h
  induction h with
  | base as x h1 hdef hc hb hx =>
    intro S out hS hU
    exact machine_base L lay hw as x S out hc hb hx hS hU
  | step as as' r' x sv h1 hdef hc hargs h5 hfix hlook hsv0 hsv hspec hK hx ih =>
    intro S out hS hU
    exact machine_step L lay hw as as' r' x sv S out h1 hc hargs h5 hfix hlook hsv0 hsv hspec.ne_undef
      hK hx hS hU ih

theorem runs_runBody (lay : Layouts) (env : Env) (ret : Ty) (body : List Stmt) (T : Nat) (v : Val)
    (h : Runs lay (fun d => execBlockD d env body) T (.ret v)) :
    Runs lay (fun d => runBodyD d env ret body) T (coerce ret v) := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  show runM (runBodyD (d' + 1) env ret body) q (wf s0 t) = _
  have e : runBodyD (d' + 1) env ret body = (execBlockD d' env body >>= fun fl =>
      match fl with
      | .ret v => pure (coerce ret v)
      | .next _ => failWith "a body ended without returning"
      | .cont _ => failWith "continue outside a loop") := rfl
  rw [e, runM_bind_ok _ _ q _ _ _ (hD d' (by omega) q s0 t hq ht)]
  rfl

theorem runs_callFn (lay : Layouts) (dec : FnDecl) (args : List Val) (T : Nat) (r : Val)
    (hlen : dec.params.length = args.length)
    (h : Runs lay (fun d => runBodyD d (bindParams dec.params args) dec.ret dec.body) T r) :
    Runs lay (fun d => callFnD d dec args) (1 + T) r := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D + 1, fun d hd q s0 t hq ht => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hb := hD d' (by omega) q s0 (t - 1) hq (by omega)
  have hlen' : (dec.params.length != args.length) = false := by simp [hlen]
  show runM (callFnD (d' + 1) dec args) q (wf s0 t) = _
  unfold callFnD
  rw [runM_bind_ok _ _ q _ () _ (runM_tick_wf q s0 t (by omega))]
  simp only [hlen', Bool.false_eq_true, ite_false]
  have := runM_try_ok (runBodyD d' (bindParams dec.params args) dec.ret dec.body)
    (fun e => throw { kind := e.kind, msg := e.msg, path := e.path ++ [dec.name.toString] }) q _ _ hb
  have hT : t - (1 + T) = t - 1 - T := by omega
  rw [hT]
  exact this


/-! ## Inversions: what a successful run of the evaluator says -/

theorem callFn_inv (d : Nat) (dec : FnDecl) (args : List Val) (p : Program) (s : EvalState)
    (v : Val) (s1 : EvalState) (h : runM (callFnD d dec args) p s = .ok (v, s1)) :
    ∃ d', d = d' + 1 ∧ 1 ≤ s.fuel ∧ dec.params.length = args.length ∧
      runM (runBodyD d' (bindParams dec.params args) dec.ret dec.body) p { s with fuel := s.fuel - 1 } =
        .ok (v, s1) := by
  cases d with
  | zero =>
    unfold callFnD depthExhausted failWith at h
    rw [runM_throw] at h
    cases h
  | succ d' =>
    refine ⟨d', rfl, ?_⟩
    unfold callFnD at h
    obtain ⟨u, s2, h1, h2⟩ := runM_bind_inv _ _ p s _ _ h
    obtain ⟨hf, rfl⟩ := runM_tick_inv p s s2 u h1
    by_cases hl : (dec.params.length != args.length) = true
    · simp only [hl, ite_true] at h2
      rw [runM_bind_error _ _ p _ _ rfl] at h2
      cases h2
    · simp only [hl, ite_false] at h2
      have hl' : dec.params.length = args.length := by simpa using hl
      refine ⟨hf, hl', ?_⟩
      exact runM_try_rethrow _ _ p _ _ h2


theorem depthExhausted_not_ok {α : Type} (p : Program) (s : EvalState) (a : α) (s1 : EvalState)
    (h : runM (depthExhausted : EvalM α) p s = .ok (a, s1)) : False := by
  unfold depthExhausted failWith at h
  rw [runM_throw] at h
  cases h

theorem runBody_inv (d : Nat) (env : Env) (ret : Ty) (body : List Stmt) (p : Program) (s : EvalState)
    (v : Val) (s1 : EvalState) (h : runM (runBodyD d env ret body) p s = .ok (v, s1)) :
    ∃ d' v0, d = d' + 1 ∧ runM (execBlockD d' env body) p s = .ok (.ret v0, s1) ∧ v = coerce ret v0 := by
  cases d with
  | zero => exact (depthExhausted_not_ok p s v s1 (by unfold runBodyD at h; exact h)).elim
  | succ d' =>
    unfold runBodyD at h
    obtain ⟨fl, s2, h1, h2⟩ := runM_bind_inv _ _ p s _ _ h
    cases fl with
    | ret v0 =>
      rw [runM_pure] at h2
      cases h2
      exact ⟨d', v0, rfl, h1, rfl⟩
    | next e => unfold failWith at h2; rw [runM_throw] at h2; cases h2
    | cont e => unfold failWith at h2; rw [runM_throw] at h2; cases h2

theorem execBlock_cons_inv (d : Nat) (env : Env) (st : Stmt) (rest : List Stmt) (p : Program)
    (s : EvalState) (fl : Flow) (s1 : EvalState)
    (h : runM (execBlockD d env (st :: rest)) p s = .ok (fl, s1)) :
    ∃ d', d = d' + 1 ∧ ∃ fl1 s2, runM (execStmtD d' env st) p s = .ok (fl1, s2) ∧
      ((∃ env', fl1 = .next env' ∧ runM (execBlockD d' env' rest) p s2 = .ok (fl, s1)) ∨
        ((∀ e, fl1 ≠ .next e) ∧ fl = fl1 ∧ s1 = s2)) := by
  cases d with
  | zero => exact (depthExhausted_not_ok p s fl s1 (by unfold execBlockD at h; exact h)).elim
  | succ d' =>
    unfold execBlockD at h
    obtain ⟨fl1, s2, h1, h2⟩ := runM_bind_inv _ _ p s _ _ h
    refine ⟨d', rfl, fl1, s2, h1, ?_⟩
    cases fl1 with
    | next env' => exact Or.inl ⟨env', rfl, h2⟩
    | ret v =>
      rw [runM_pure] at h2; cases h2
      exact Or.inr ⟨(by intro e h; cases h), rfl, rfl⟩
    | cont e =>
      rw [runM_pure] at h2; cases h2
      exact Or.inr ⟨(by intro e h; cases h), rfl, rfl⟩

theorem scoped_inv (d : Nat) (outer inner : Env) (b : List Stmt) (p : Program) (s : EvalState)
    (fl' : Flow) (s1 : EvalState) (h : runM (scopedBlockD d outer inner b) p s = .ok (fl', s1)) :
    ∃ d' fl, d = d' + 1 ∧ runM (execBlockD d' inner b) p s = .ok (fl, s1) ∧ fl' = trimFlow outer fl := by
  cases d with
  | zero => exact (depthExhausted_not_ok p s fl' s1 (by unfold scopedBlockD at h; exact h)).elim
  | succ d' =>
    unfold scopedBlockD at h
    obtain ⟨fl, s2, h1, h2⟩ := runM_bind_inv _ _ p s _ _ h
    cases fl with
    | next e => rw [runM_pure] at h2; cases h2; exact ⟨d', .next e, rfl, h1, rfl⟩
    | cont e => rw [runM_pure] at h2; cases h2; exact ⟨d', .cont e, rfl, h1, rfl⟩
    | ret v => rw [runM_pure] at h2; cases h2; exact ⟨d', .ret v, rfl, h1, rfl⟩

theorem return_inv (d : Nat) (env : Env) (e : Expr) (p : Program) (s : EvalState) (fl : Flow)
    (s1 : EvalState) (h : runM (execStmtD d env (.return_ e)) p s = .ok (fl, s1)) :
    ∃ d' x, d = d' + 1 ∧ runM (evalExprD d' env e) p s = .ok (x, s1) ∧ fl = .ret x := by
  cases d with
  | zero => exact (depthExhausted_not_ok p s fl s1 (by unfold execStmtD at h; exact h)).elim
  | succ d' =>
    unfold execStmtD at h
    obtain ⟨x, s2, h1, h2⟩ := runM_bind_inv _ _ p s _ _ h
    rw [runM_pure] at h2
    cases h2
    exact ⟨d', x, rfl, h1, rfl⟩

theorem if_inv (d : Nat) (env : Env) (c : Expr) (tb eb : List Stmt) (p : Program) (s : EvalState)
    (fl : Flow) (s1 : EvalState) (h : runM (execStmtD d env (.if_ c tb eb)) p s = .ok (fl, s1)) :
    ∃ d', d = d' + 1 ∧ 1 ≤ s.fuel ∧ ∃ cv s2,
      runM (evalExprD d' env c) p { s with fuel := s.fuel - 1 } = .ok (cv, s2) ∧
      ((cv = .bool true ∧ runM (scopedBlockD d' env env tb) p s2 = .ok (fl, s1)) ∨
       (cv = .bool false ∧ runM (scopedBlockD d' env env eb) p s2 = .ok (fl, s1))) := by
  cases d with
  | zero => exact (depthExhausted_not_ok p s fl s1 (by unfold execStmtD at h; exact h)).elim
  | succ d' =>
    unfold execStmtD at h
    obtain ⟨u, s2, h1, h2⟩ := runM_bind_inv _ _ p s _ _ h
    obtain ⟨hf, rfl⟩ := runM_tick_inv p s s2 u h1
    obtain ⟨cv, s3, h3, h4⟩ := runM_bind_inv _ _ p _ _ _ h2
    refine ⟨d', rfl, hf, cv, s3, h3, ?_⟩
    cases cv with
    | bool b =>
      cases b
      · exact Or.inr ⟨rfl, h4⟩
      · exact Or.inl ⟨rfl, h4⟩
    | _ => all_goals (unfold failWith at h4; rw [runM_throw] at h4; cases h4)

theorem prim_inv (d : Nat) (E : Env) (op : Prim) (as : List Expr) (hst : Strict op as) (p : Program) (s : EvalState)
    (x : Val) (s1 : EvalState) (h : runM (evalExprD d E (.prim op as)) p s = .ok (x, s1)) :
    ∃ d' xs s2, d = d' + 1 ∧ runM (as.mapM (evalExprD d' E)) p s = .ok (xs, s2) ∧
      runM (evalPrim (applyValD d') op xs) p s2 = .ok (x, s1) := by
  cases d with
  | zero => exact (depthExhausted_not_ok p s x s1 (by unfold evalExprD at h; exact h)).elim
  | succ d' =>
    rw [eval_prim_strict d' E op as hst] at h
    obtain ⟨xs, s2, h1, h2⟩ := runM_bind_inv _ _ p s _ _ h
    exact ⟨d', xs, s2, rfl, h1, h2⟩

theorem call_inv (d : Nat) (E : Env) (f : Lean.Name) (args : List Expr) (p : Program) (s : EvalState)
    (x : Val) (s1 : EvalState) (h : runM (evalExprD d E (.call f args)) p s = .ok (x, s1)) :
    ∃ d' vs s2 dec, d = d' + 1 ∧ runM (args.mapM (evalExprD d' E)) p s = .ok (vs, s2) ∧
      p.fns[f]? = some dec ∧ runM (callFnD d' dec vs) p s2 = .ok (x, s1) := by
  cases d with
  | zero => exact (depthExhausted_not_ok p s x s1 (by unfold evalExprD at h; exact h)).elim
  | succ d' =>
    unfold evalExprD at h
    obtain ⟨vs, s2, h1, h2⟩ := runM_bind_inv _ _ p s _ _ h
    obtain ⟨pp, s3, h3, h4⟩ := runM_bind_inv _ _ p s2 _ _ h2
    have hp : pp = p ∧ s3 = s2 := by
      have : runM (read : EvalM Program) p s2 = .ok (p, s2) := rfl
      rw [this] at h3; cases h3; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hp
    cases hf : pp.fns[f]? with
    | none =>
      rw [hf] at h4
      unfold refuse at h4
      rw [runM_throw] at h4
      cases h4
    | some dec =>
      rw [hf] at h4
      exact ⟨d', vs, s3, dec, rfl, h1, rfl, h4⟩


/-! ## Pure lists -/

inductive F2 (lay : Layouts) (E : Env) : List Expr → List Val → Prop
  | nil : F2 lay E [] []
  | cons {e x es xs} : PE lay E e x → F2 lay E es xs → F2 lay E (e :: es) (x :: xs)

theorem PEL_of_forall2 (lay : Layouts) (E : Env) {es : List Expr} {xs : List Val}
    (h : F2 lay E es xs) : PEL lay E es xs := by
  induction h with
  | nil => exact PEL_nil _ _
  | cons h1 _ ih => exact PEL_cons _ _ _ _ _ _ h1 ih

theorem forall2_cong (lay : Layouts) (S : String → Prop) (E E' : Env) {es : List Expr} {xs : List Val}
    (hs : ∀ a ∈ es, SimpleOn S a) (hl : ∀ n, S n → E.lookup n = E'.lookup n)
    (h : F2 lay E es xs) : F2 lay E' es xs := by
  induction h with
  | nil => exact F2.nil
  | cons h1 _ ih =>
    exact F2.cons (PE_cong lay S E E' _ _ (hs _ (by simp)) hl h1) (ih (fun a ha => hs a (by simp [ha])))

theorem mapM_append_inv {α β : Type} (f : α → EvalM β) (p : Program) :
    ∀ (l1 l2 : List α) (s : EvalState) (vs : List β) (s2 : EvalState),
    runM ((l1 ++ l2).mapM f) p s = .ok (vs, s2) →
    ∃ vs1 s1 vs2, runM (l1.mapM f) p s = .ok (vs1, s1) ∧ runM (l2.mapM f) p s1 = .ok (vs2, s2) ∧
      vs = vs1 ++ vs2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 s vs s2 h
    exact ⟨[], s, vs, by rw [List.mapM_nil]; rfl, by simpa using h, rfl⟩
  | cons a l1 ih =>
    intro l2 s vs s2 h
    rw [List.cons_append] at h
    obtain ⟨b, bs, s1, h1, h2, rfl⟩ := runM_mapM_cons_inv _ _ _ p s vs s2 h
    obtain ⟨vs1, s3, vs2, h3, h4, rfl⟩ := ih l2 s1 bs s2 h2
    exact ⟨b :: vs1, s3, vs2, runM_mapM_cons_ok _ a l1 p s s1 s3 b vs1 h1 h3, h4, rfl⟩

/-- A list of pure expressions: the state is unchanged, each has a denotation. -/
theorem forall2_of_pure (lay : Layouts) (E : Env) (d : Nat) (p : Program) (hp : p.layouts = lay) :
    ∀ (es : List Expr) (s : EvalState) (xs : List Val) (s' : EvalState),
    (∀ a ∈ es, PureE lay a) → runM (es.mapM (evalExprD d E)) p s = .ok (xs, s') →
    s' = s ∧ F2 lay E es xs ∧ ∀ x ∈ xs, x ≠ .undef := by
  intro es
  induction es with
  | nil =>
    intro s xs s' _ h
    rw [List.mapM_nil, runM_pure] at h
    cases h
    exact ⟨rfl, F2.nil, by simp⟩
  | cons a es ih =>
    intro s xs s' hpure h
    obtain ⟨b, bs, s1, h1, h2, rfl⟩ := runM_mapM_cons_inv _ _ _ p s xs s' h
    obtain ⟨hs1, hb, hpe⟩ := hpure a (by simp) p E d s b s1 hp h1
    rw [hs1] at h2
    obtain ⟨hs2, hrest, hdef⟩ := ih s bs s' (fun a ha => hpure a (by simp [ha])) h2
    exact ⟨hs2, F2.cons hpe hrest, by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hb; exact hdef x hx⟩

theorem PE_prim_op (lay : Layouts) (E : Env) (op : Prim) (as : List Expr) (xs : List Val) (x : Val)
    (hargs : PEL lay E as xs) (hst : Strict op as)
    (hop : ∃ D, ∀ d, D ≤ d → ∀ (q : Program) (s : EvalState), q.layouts = lay →
      runM (evalPrim (applyValD d) op xs) q s = .ok (x, s)) :
    PE lay E (.prim op as) x := by
  obtain ⟨D, hD⟩ := hargs
  obtain ⟨D2, hD2⟩ := hop
  refine ⟨max D D2 + 1, fun d hd q s hq => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have e := eval_prim_strict d' E op as hst
  rw [e, runM_bind_ok _ _ q s xs s (hD d' (by omega) q s hq)]
  exact hD2 d' (by omega) q s hq

/-- A primitive that is state-free: wherever it succeeds it leaves the state alone, has a defined
value, and succeeds the same way from every state at every larger depth. The hypothesis on the
operator of the recursive case (see `PureE`). -/
def PureOp (lay : Layouts) (op : Prim) : Prop :=
  ∀ (q : Program) (d : Nat) (xs : List Val) (s : EvalState) (x : Val) (s' : EvalState),
    q.layouts = lay → runM (evalPrim (applyValD d) op xs) q s = .ok (x, s') →
    s' = s ∧ x ≠ .undef ∧ ∃ D, ∀ d', D ≤ d' → ∀ (q' : Program) (s2 : EvalState), q'.layouts = lay →
      runM (evalPrim (applyValD d') op xs) q' s2 = .ok (x, s2)

theorem bindParams_lookup : ∀ (ps : List (String × Ty)) (as : List Val) (n : String) (sv : Val),
    (bindParams ps as).lookup n = some sv →
    ∃ a ∈ as, ∃ t, ps.lookup n = some t ∧ sv = coerce t a
  | [], _, n, sv, h => by simp [bindParams] at h
  | _ :: _, [], n, sv, h => by simp [bindParams] at h
  | (m, t) :: ps, a :: as, n, sv, h => by
    simp only [bindParams, List.zip_cons_cons, List.map_cons, List.lookup] at h
    by_cases hn : n == m
    · simp only [hn, ite_true] at h
      cases h
      exact ⟨a, by simp, t, by simp [List.lookup, hn], rfl⟩
    · simp only [hn, Bool.false_eq_true, ite_false] at h
      obtain ⟨a', ha', t', ht', hsv⟩ := bindParams_lookup ps as n sv h
      exact ⟨a', by simp [ha'], t', by simp [List.lookup, hn, ht'], hsv⟩

theorem lookup_of_mem_keys (P : Env) (n : String) (h : n ∈ P.map (·.1)) : ∃ x, P.lookup n = some x := by
  induction P with
  | nil => simp at h
  | cons b P ih =>
    obtain ⟨k, w⟩ := b
    by_cases hk : n = k
    · subst hk; exact ⟨w, lookup_eq _ _ _⟩
    · have : n ∈ P.map (·.1) := by simpa [hk] using h
      obtain ⟨x, hx⟩ := ih this
      exact ⟨x, by rw [lookup_ne _ _ hk]; exact hx⟩


/-! ## The original run -/

theorem F2.append {lay : Layouts} {E : Env} {es1 es2 : List Expr} {xs1 xs2 : List Val}
    (h1 : F2 lay E es1 xs1) (h2 : F2 lay E es2 xs2) : F2 lay E (es1 ++ es2) (xs1 ++ xs2) := by
  induction h1 with
  | nil => simpa using h2
  | cons h _ ih => exact F2.cons h ih

theorem F2.length_eq {lay : Layouts} {E : Env} {es : List Expr} {xs : List Val}
    (h : F2 lay E es xs) : xs.length = es.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem execBlock_nil_inv (d : Nat) (env : Env) (p : Program) (s : EvalState) (fl : Flow)
    (s1 : EvalState) (h : runM (execBlockD d env []) p s = .ok (fl, s1)) : fl = .next env := by
  cases d <;> (unfold execBlockD at h; rw [runM_pure] at h; cases h; rfl)

theorem trimFlow_ret (outer : Env) (fl : Flow) (v : Val) (h : trimFlow outer fl = .ret v) :
    fl = .ret v := by
  cases fl <;> simp [trimFlow] at h ⊢ <;> exact h

/-- A block of one statement that returns: the statement returns. -/
theorem block_single_ret (d : Nat) (env : Env) (st : Stmt) (p : Program) (s : EvalState) (v : Val)
    (s1 : EvalState) (h : runM (execBlockD d env [st]) p s = .ok (.ret v, s1)) :
    ∃ d', d = d' + 1 ∧ runM (execStmtD d' env st) p s = .ok (.ret v, s1) := by
  obtain ⟨d', rfl, fl1, s2, hs, hc⟩ := execBlock_cons_inv d env st [] p s _ s1 h
  refine ⟨d', rfl, ?_⟩
  rcases hc with ⟨env', rfl, hr⟩ | ⟨_, rfl, rfl⟩
  · have := execBlock_nil_inv _ _ _ _ _ _ hr
    cases this
  · exact hs

theorem scoped_ret (d : Nat) (env : Env) (b : List Stmt) (p : Program) (s : EvalState) (v : Val)
    (s1 : EvalState) (h : runM (scopedBlockD d env env b) p s = .ok (.ret v, s1)) :
    ∃ d', d = d' + 1 ∧ runM (execBlockD d' env b) p s = .ok (.ret v, s1) := by
  obtain ⟨d', fl, rfl, h1, h2⟩ := scoped_inv d env env b p s _ s1 h
  have := trimFlow_ret _ _ _ h2.symm
  subst this
  exact ⟨d', rfl, h1⟩

structure Lin.Pure (L : Lin) (lay : Layouts) : Prop where
  c : PureE lay L.c
  b : PureE lay L.b
  args : ∀ a ∈ L.args, PureE lay a
  pp : ∀ a ∈ L.pre ++ L.post, PureE lay a
  op : PureOp lay L.op
  strict : ∀ e : Expr, Strict L.op (L.pre ++ e :: L.post)
  /-- The arguments of the recursive call are already of the parameter types, so binding them
  (which coerces) changes nothing. -/
  typed : ∀ (P : Env) (as' : List Val), PEL lay P L.args as' →
    bindParams L.fd.params as' = L.names.zip as'

theorem orig_spec (L : Lin) (lay : Layouts) (hw : L.WF) (hp : L.Pure lay) :
    ∀ (d : Nat) (p : Program) (s : EvalState) (as : List Val) (v : Val) (s1 : EvalState),
    p.layouts = lay → p.fns[L.fd.name]? = some L.fd → L.fd.body = L.origBody →
    (∀ a ∈ as, a ≠ .undef) → runM (callFnD d L.fd as) p s = .ok (v, s1) → L.Spec lay as v := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro p s as v s1 hlay hfn hbody hdef h
  obtain ⟨d1, rfl, hf, hlen, hb⟩ := callFn_inv _ _ _ p s v s1 h
  rw [hbody] at hb
  unfold Lin.origBody at hb
  obtain ⟨d2, v0, rfl, hex, rfl⟩ := runBody_inv _ _ _ _ _ _ _ _ hb
  have hlenN : L.names.length = L.fd.params.length := by simp [Lin.names]
  have hasl : as.length = L.names.length := by omega
  obtain ⟨d3, hd3, hif⟩ := block_single_ret _ _ _ _ _ _ _ hex
  subst hd3
  obtain ⟨d4, hd4, hf2, cv, s3, hc, hcases⟩ := if_inv _ _ _ _ _ _ _ _ _ hif
  subst hd4
  obtain ⟨hs3, hcn, hpc⟩ := hp.c p (bindParams L.fd.params as) d4 _ cv s3 hlay hc
  rcases hcases with ⟨rfl, hbr⟩ | ⟨rfl, hbr⟩
  · -- the base case
    obtain ⟨d5, hd5, hblk⟩ := scoped_ret _ _ _ _ _ _ _ hbr
    obtain ⟨d6, hd6, hst⟩ := block_single_ret _ _ _ _ _ _ _ hblk
    obtain ⟨d7, x, hd7, hev, hfl⟩ := return_inv _ _ _ _ _ _ _ hst
    cases hfl
    obtain ⟨_, hxn, hpb⟩ := hp.b p (bindParams L.fd.params as) d7 _ v0 _ hlay hev
    exact Lin.Spec.base as v0 hasl hdef hpc hpb hxn
  · -- the recursive case
    obtain ⟨d5, hd5, hblk⟩ := scoped_ret _ _ _ _ _ _ _ hbr
    obtain ⟨d6, hd6, hst⟩ := block_single_ret _ _ _ _ _ _ _ hblk
    obtain ⟨d7, x, hd7, hev, hfl⟩ := return_inv _ _ _ _ _ _ _ hst
    cases hfl
    obtain ⟨d8, xs, s4, hd8, hmap, hprim⟩ := prim_inv _ _ _ _ (hp.strict _) _ _ _ _ hev
    obtain ⟨xs1, s5, xs2, hm1, hm2, rfl⟩ := mapM_append_inv _ p _ _ _ _ _ hmap
    obtain ⟨hs5, hF1, hd1⟩ := forall2_of_pure lay (bindParams L.fd.params as) d8 p hlay _ _ _ _
      (fun a ha => hp.pp a (List.mem_append.mpr (Or.inl ha))) hm1
    obtain ⟨r', bs, s6, hcall, hm3, rfl⟩ := runM_mapM_cons_inv _ _ _ p _ _ _ hm2
    obtain ⟨d9, vs, s7, dec, hd9, hargs, hdec, hrun⟩ := call_inv _ _ _ _ p _ _ _ hcall
    rw [hfn] at hdec
    cases hdec
    obtain ⟨hs7, hFa, hda⟩ := forall2_of_pure lay (bindParams L.fd.params as) d9 p hlay _ _ _ _ hp.args hargs
    have hspec := ih d9 (by omega) p s7 vs r' _ hlay hfn hbody hda hrun
    obtain ⟨hs8, hF3, hd3'⟩ := forall2_of_pure lay (bindParams L.fd.params as) d8 p hlay _ _ _ _
      (fun a ha => hp.pp a (List.mem_append.mpr (Or.inr ha))) hm3
    obtain ⟨_, hxn, D0, hD0⟩ := hp.op p d8 _ _ _ _ hlay hprim
    -- the saved value
    have hkeys : (bindParams L.fd.params as).map (·.1) = L.names := by
      simp only [Lin.names]
      exact bindParams_keys _ _ (by rw [hasl]; exact hlenN)
    obtain ⟨sv, hsv⟩ := lookup_of_mem_keys (bindParams L.fd.params as) L.v (by rw [hkeys]; exact hw.v_mem)
    obtain ⟨a0, ha0, t0, ht0, hsvc⟩ := bindParams_lookup _ _ _ _ hsv
    have hsvd : sv ≠ .undef := by rw [hsvc]; exact coerce_ne_undef _ _ (hdef a0 ha0)
    have ht : t0 = L.tyv := by rw [hw.tyv_eq] at ht0; exact (Option.some.inj ht0).symm
    subst ht
    have hsvf : coerce L.tyv sv = sv := by rw [hsvc, coerce_idem]
    have hr' := hspec.ne_undef
    have hlenA : vs.length = L.names.length := by
      rw [hFa.length_eq]; exact hw.arity
    have hpelA : PEL lay (bindParams L.fd.params as) L.args vs := PEL_of_forall2 lay (bindParams L.fd.params as) hFa
    -- the value of the recursive case in the small environment
    let E' : Env := [(L.rv, r'), (L.v, sv)]
    have hlk : ∀ n, n = L.v → (bindParams L.fd.params as).lookup n = E'.lookup n := by
      intro n hn
      subst hn
      have : L.v ≠ L.rv := fun h => hw.rv_fresh (h ▸ hw.v_mem)
      simp only [E', lookup_ne _ _ this, lookup_eq]
      exact hsv
    have hFpre : F2 lay E' L.pre xs1 :=
      forall2_cong lay (· = L.v) (bindParams L.fd.params as) E' (fun a ha => hw.simpPP a (by simp [ha]))
        (fun n hn => hlk n hn) hF1
    have hFpost : F2 lay E' L.post bs :=
      forall2_cong lay (· = L.v) (bindParams L.fd.params as) E' (fun a ha => hw.simpPP a (by simp [ha]))
        (fun n hn => hlk n hn) hF3
    have hFrv : F2 lay E' (.var L.rv :: L.post) (r' :: bs) :=
      F2.cons (PE_var lay E' L.rv r' (by simp [E', lookup_eq]) hr') hFpost
    have hPEe : PE lay E' L.e' v0 := by
      refine PE_prim_op lay E' L.op _ _ v0 (PEL_of_forall2 lay E' (F2.append hFpre hFrv))
        (hp.strict _) ⟨D0, hD0⟩
    exact Lin.Spec.step as vs r' v0 sv hasl hdef hpc (PEL_of_forall2 lay (bindParams L.fd.params as) hFa) hlenA
      (hp.typed (bindParams L.fd.params as) vs hpelA) hsv hsvd hsvf hspec hPEe hxn

/-! ## The function, rewritten -/

/-- The rewritten function: the same declaration with the machine's body. -/
def Lin.coreFn (L : Lin) : FnDecl := { L.fd with body := L.coreBody }

/-- The program with the function replaced by its rewrite. -/
def Lin.rewrite (L : Lin) (p : Program) : Program :=
  { p with fns := p.fns.insert L.fd.name L.coreFn }

theorem PE_stack_new (lay : Layouts) (E : Env) : PE lay E (.prim .stack_new []) (.list []) :=
  PE_prim_arms lay E _ _ [] _ (PEL_nil _ _) (fun ap => arms_stack_new ap) (by simp [Strict])

/-- The theorem, for the recursions of the shape `Lin`: if the original function returns `v` at
some fuel, the rewritten one returns `v` at some fuel. -/
theorem unrecurse_lin (L : Lin) (lay : Layouts) (hw : L.WF) (hp : L.Pure lay) (p : Program)
    (hlay : p.layouts = lay) (hfn : p.fns[L.fd.name]? = some L.fd) (hbody : L.fd.body = L.origBody)
    (as : List Val) (hdef : ∀ a ∈ as, a ≠ .undef) (v : Val) (fuel : Nat)
    (h : evalCall p L.fd.name as fuel = .ok v) :
    ∃ fuel', evalCall (L.rewrite p) L.fd.name as fuel' = .ok v := by
  rw [evalCall_some p _ as fuel L.fd hfn] at h
  obtain ⟨s1, hrun⟩ : ∃ s1, runM (callFnD (depthBound p fuel) L.fd as) p { fuel := fuel } = .ok (v, s1) := by
    cases hr : runM (callFnD (depthBound p fuel) L.fd as) p { fuel := fuel } with
    | error e => rw [hr] at h; simp [projV] at h
    | ok x =>
      obtain ⟨v', s'⟩ := x
      rw [hr] at h
      simp only [projV, Except.ok.injEq] at h
      subst h
      exact ⟨s', rfl⟩
  obtain ⟨_, _, _, hlen, _⟩ := callFn_inv _ _ _ p _ v s1 hrun
  have hspec := orig_spec L lay hw hp _ p _ as v s1 hlay hfn hbody hdef hrun
  obtain ⟨w2, hw2, T, hT⟩ := machine_runs L lay hw as v hspec [] v (by simp) (by simp [UnwR])
  have hP := bindParams L.fd.params as
  have h1 := runs_var lay (bindParams L.fd.params as) L.SK (.list L.tyv) (.prim .stack_new [])
    (.list []) (PE_stack_new lay _)
  have h2 := runs_var lay ((L.SK, coerce (.list L.tyv) (.list [])) :: bindParams L.fd.params as)
    L.D .nat Lin.lit0 (.nat 0) (PE_lit lay _ (.nat 0))
  have hmenv : (L.D, coerce .nat (.nat 0)) :: (L.SK, coerce (.list L.tyv) (.list [])) ::
      bindParams L.fd.params as = L.menv [] (bindParams L.fd.params as) := rfl
  rw [hmenv] at h2
  have h3 := runs_cons_stop lay (L.menv [] (bindParams L.fd.params as)) (.loop L.loopBody) [] T
    (.ret w2) (by intro e h; cases h) (runs_loop_stmt lay _ _ _ _ hT)
  have h4 := runs_cons_next lay _ _ _ _ _ _ _ h2 h3
  have h5 := runs_cons_next lay _ _ _ _ _ _ _ h1 h4
  have h6 : Runs lay (fun d => execBlockD d (bindParams L.fd.params as) L.coreBody) _ (.ret w2) := h5
  have h7 := runs_runBody lay _ L.fd.ret L.coreBody _ w2 h6
  have h8 := runs_callFn lay L.coreFn as _ _ hlen h7
  obtain ⟨T', hrun'⟩ : ∃ T', Runs lay (fun d => callFnD d L.coreFn as) T' (coerce L.fd.ret w2) := ⟨_, h8⟩
  obtain ⟨Dd, hD⟩ := hrun'
  have hlay' : (L.rewrite p).layouts = lay := hlay
  have hfn' : (L.rewrite p).fns[L.fd.name]? = some L.coreFn := by
    simp [Lin.rewrite]
  refine ⟨max Dd T', ?_⟩
  rw [evalCall_some _ _ as _ L.coreFn hfn']
  have hdep : Dd ≤ depthBound (L.rewrite p) (max Dd T') := by
    unfold depthBound
    have : max Dd T' + 1 ≤ (max Dd T' + 1) * ((L.rewrite p).nodes + 8) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have := Nat.le_max_left Dd T'
    omega
  have hres := hD _ hdep (L.rewrite p) { fuel := max Dd T' } (max Dd T') hlay' (Nat.le_max_right _ _)
  have hres' : runM (callFnD (depthBound (L.rewrite p) (max Dd T')) L.coreFn as) (L.rewrite p)
      { fuel := max Dd T' } = .ok (coerce L.fd.ret w2, wf { fuel := max Dd T' } (max Dd T' - T')) := hres
  rw [hres']
  simp only [projV, hw2]

#print axioms orig_spec
#print axioms unrecurse_lin

end Correctness.Passes
