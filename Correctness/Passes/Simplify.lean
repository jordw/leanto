import Correctness.Eval.Fuel
import Leanto.IR.Simplify

/-!
# Simplify preserves meaning (proposals/proofs-0.8.md, M3)

`Leanto/IR/Simplify.lean` rewrites Core IR. Its rules are proved here against
the total evaluator (`Leanto/IR/Eval.lean`), one rule at a time, in the form
the pass applies them: a block before, the block after, run from the same state.

A rule that moves a Bool operand past a branch (`if x then r else x` becomes
`x && r`, `if x then x else r` becomes `x || r`) evaluates `r` where the
original did not. The evaluator is strict in its primitive arguments, so the
rule is sound here only when `r` cannot fault and leaves the state alone. That
is the hypothesis `StateFreeBool`, stated for the operand, not assumed of the
pass.

The rules that rewrite a branch to a value (`if c then return false else
return true` to `return (!c)`, `if c then return true else return false` to
`return c`) evaluate the condition once in both, under the same hypothesis.

Every conclusion has the same shape: the original block, run from `s`, returns
the same flow as the rewritten block, run from `s`, and the original ends with
the state of the rewritten block with one unit of fuel less (the `tick` of the
`if` that the rule removes). Fuel is the only state the rules change.

Not proved here: the pass as a whole (its traversal, `inlineTemps` and
`dropDead`, and the preconditions those need on the names and the
assignments of a body). See the module's end and docs/findings.md.
-/

namespace Correctness.Passes

open Leanto.IR Leanto.IR.Eval Correctness.Eval

/-- An expression `r` whose value at Bool `c` does not depend on the state, at
any depth: it reads variables and computes, and makes no call and allocates
nothing. The hypothesis the operand rules need (see the module comment). -/
def StateFreeBool (p : Program) (env : Env) (r : Expr) (c : Bool) : Prop :=
  ∀ k, 1 ≤ k → ∀ st : EvalState, runM (evalExprD k env r) p st = .ok (.bool c, st)

/-- `tick` from a state with fuel spends one unit. -/
theorem runM_tick_shift (p : Program) (s : EvalState) (h : 1 ≤ s.fuel) :
    runM tick p s = .ok ((), { s with fuel := s.fuel - 1 }) :=
  runM_tick_succ p s (by omega)

theorem block_single_ret (d : Nat) (p : Program) (env : Env) (st : Stmt) (s s1 : EvalState) (v : Val)
    (h : runM (execStmtD d env st) p s = .ok (.ret v, s1)) :
    runM (execBlockD (d + 1) env [st]) p s = .ok (.ret v, s1) := by
  have e : execBlockD (d + 1) env [st] = (execStmtD d env st >>= fun fl => match fl with
      | .next env' => execBlockD d env' []
      | fl => pure fl) := rfl
  rw [e, runM_bind_ok _ _ p s _ s1 h]
  rfl

theorem scoped_ret (d : Nat) (p : Program) (outer inner : Env) (b : List Stmt) (s s1 : EvalState) (v : Val)
    (h : runM (execBlockD d inner b) p s = .ok (.ret v, s1)) :
    runM (scopedBlockD (d + 1) outer inner b) p s = .ok (.ret v, s1) := by
  have e : scopedBlockD (d + 1) outer inner b = (execBlockD d inner b >>= fun fl =>
      match fl with
      | .next e => pure (Flow.next (e.drop (e.length - outer.length)))
      | .cont e => pure (Flow.cont (e.drop (e.length - outer.length)))
      | .ret v => pure (Flow.ret v)) := rfl
  rw [e, runM_bind_ok _ _ p s _ s1 h]
  rfl

theorem mapM_two (f : Expr → EvalM Val) (a b : Expr) (p : Program) (s : EvalState) (va vb : Val)
    (ha : runM (f a) p s = .ok (va, s)) (hb : runM (f b) p s = .ok (vb, s)) :
    runM ([a, b].mapM f) p s = .ok ([va, vb], s) := by
  have e : [a, b].mapM f = (f a >>= fun x => f b >>= fun y => pure [x, y]) := rfl
  rw [e, runM_bind_ok _ _ p s va s ha, runM_bind_ok _ _ p s vb s hb]
  rfl

theorem mapM_one (f : Expr → EvalM Val) (a : Expr) (p : Program) (s : EvalState) (va : Val)
    (ha : runM (f a) p s = .ok (va, s)) :
    runM ([a].mapM f) p s = .ok ([va], s) := by
  have e : [a].mapM f = (f a >>= fun x => pure [x]) := rfl
  rw [e, runM_bind_ok _ _ p s va s ha]
  rfl

theorem var_bool (d : Nat) (p : Program) (env : Env) (x : String) (b : Bool) (s : EvalState)
    (h : env.lookup x = some (.bool b)) :
    runM (evalExprD (d + 1) env (.var x)) p s = .ok (.bool b, s) := by
  have e : evalExprD (d + 1) env (.var x) = lookupVar env x := rfl
  rw [e]
  unfold lookupVar
  rw [h]
  rfl

/-- The `if` statement: one tick, then the branch the condition picks (a block
run in the enclosing scope). -/
theorem if_run (d : Nat) (p : Program) (env : Env) (cond : Expr) (t e : List Stmt) (b : Bool)
    (s : EvalState) (hf : 1 ≤ s.fuel)
    (hc : runM (evalExprD (d + 1) env cond) p { s with fuel := s.fuel - 1 } = .ok (.bool b, { s with fuel := s.fuel - 1 })) :
    runM (execStmtD (d + 2) env (.if_ cond t e)) p s
      = runM (scopedBlockD (d + 1) env env (if b then t else e)) p { s with fuel := s.fuel - 1 } := by
  have hst : execStmtD (d + 2) env (.if_ cond t e) =
      (tick >>= fun _ => evalExprD (d + 1) env cond >>= fun v => match v with
        | .bool true => scopedBlockD (d + 1) env env t
        | .bool false => scopedBlockD (d + 1) env env e
        | w => failWith s!"an if on {w.describe}") := rfl
  rw [hst, runM_bind_ok _ _ p s _ _ (runM_tick_shift p s hf), runM_bind_ok _ _ p _ _ _ hc]
  cases b <;> rfl

/-- A block `[return e]` in scope, when `e` is a value the evaluator computes. -/
theorem scoped_return (d : Nat) (p : Program) (env : Env) (e : Expr) (w : Val) (s : EvalState)
    (h : runM (evalExprD d env e) p s = .ok (w, s)) :
    runM (scopedBlockD (d + 3) env env [.return_ e]) p s = .ok (.ret w, s) := by
  apply scoped_ret (d + 2) p env env _ _ _ w
  apply block_single_ret (d + 1) p env _ _ _ w
  have ex : execStmtD (d + 1) env (.return_ e) = (evalExprD d env e >>= fun v => pure (.ret v)) := rfl
  rw [ex, runM_bind_ok _ _ p s _ s h]
  rfl

/-- `if x then return r else return x` evaluates as the and-rule says, from `s`,
when `r` is a state-free Bool (see `StateFreeBool`). -/
theorem and_rule (p : Program) (env : Env) (x : String) (r : Expr) (b c : Bool) (s : EvalState)
    (n : Nat) (hx : env.lookup x = some (.bool b)) (hr : StateFreeBool p env r c)
    (hf : 1 ≤ s.fuel) :
    runM (execBlockD (n + 6) env [.if_ (.var x) [.return_ r] [.return_ (.var x)]]) p s
        = .ok (.ret (.bool (b && c)), { s with fuel := s.fuel - 1 }) ∧
    runM (execBlockD (n + 6) env [.return_ (.prim .bool_and [.var x, r])]) p s
        = .ok (.ret (.bool (b && c)), s) := by
  constructor
  · apply block_single_ret (n + 5) p env _ s _ (.bool (b && c))
    rw [if_run (n + 3) p env (.var x) _ _ b s hf (var_bool (n + 3) p env x b _ hx)]
    cases b
    · have hv := scoped_return (n + 1) p env (.var x) (.bool false) { s with fuel := s.fuel - 1 }
        (var_bool n p env x false _ hx)
      simpa using hv
    · have hv := scoped_return (n + 1) p env r (.bool c) { s with fuel := s.fuel - 1 }
        (hr (n + 1) (by omega) _)
      simpa using hv
  · apply block_single_ret (n + 5) p env _ s s (.bool (b && c))
    have hm := mapM_two (evalExprD (n + 3) env) (.var x) r p s (.bool b) (.bool c)
      (var_bool (n + 2) p env x b s hx) (hr (n + 3) (by omega) s)
    have hp : runM (evalExprD (n + 4) env (.prim .bool_and [.var x, r])) p s = .ok (.bool (b && c), s) := by
      have e : evalExprD (n + 4) env (.prim .bool_and [.var x, r])
          = ([Expr.var x, r].mapM (evalExprD (n + 3) env) >>= fun vs => evalPrim (applyValD (n + 3)) .bool_and vs) := rfl
      rw [e, runM_bind_ok _ _ p s _ s hm]
      rfl
    have e : execStmtD (n + 5) env (.return_ (.prim .bool_and [.var x, r]))
        = (evalExprD (n + 4) env (.prim .bool_and [.var x, r]) >>= fun v => pure (.ret v)) := rfl
    rw [e, runM_bind_ok _ _ p s _ s hp]
    rfl

/-- `if x then return x else return r` is `return (x || r)`, as the or-rule
says, from `s`, when `r` is a state-free Bool. -/
theorem or_rule (p : Program) (env : Env) (x : String) (r : Expr) (b c : Bool) (s : EvalState)
    (n : Nat) (hx : env.lookup x = some (.bool b)) (hr : StateFreeBool p env r c)
    (hf : 1 ≤ s.fuel) :
    runM (execBlockD (n + 6) env [.if_ (.var x) [.return_ (.var x)] [.return_ r]]) p s
        = .ok (.ret (.bool (b || c)), { s with fuel := s.fuel - 1 }) ∧
    runM (execBlockD (n + 6) env [.return_ (.prim .bool_or [.var x, r])]) p s
        = .ok (.ret (.bool (b || c)), s) := by
  constructor
  · apply block_single_ret (n + 5) p env _ s _ (.bool (b || c))
    rw [if_run (n + 3) p env (.var x) _ _ b s hf (var_bool (n + 3) p env x b _ hx)]
    cases b
    · have hv := scoped_return (n + 1) p env r (.bool c) { s with fuel := s.fuel - 1 }
        (hr (n + 1) (by omega) _)
      simpa using hv
    · have hv := scoped_return (n + 1) p env (.var x) (.bool true) { s with fuel := s.fuel - 1 }
        (var_bool n p env x true _ hx)
      simpa using hv
  · apply block_single_ret (n + 5) p env _ s s (.bool (b || c))
    have hm := mapM_two (evalExprD (n + 3) env) (.var x) r p s (.bool b) (.bool c)
      (var_bool (n + 2) p env x b s hx) (hr (n + 3) (by omega) s)
    have hp : runM (evalExprD (n + 4) env (.prim .bool_or [.var x, r])) p s = .ok (.bool (b || c), s) := by
      have e : evalExprD (n + 4) env (.prim .bool_or [.var x, r])
          = ([Expr.var x, r].mapM (evalExprD (n + 3) env) >>= fun vs => evalPrim (applyValD (n + 3)) .bool_or vs) := rfl
      rw [e, runM_bind_ok _ _ p s _ s hm]
      rfl
    have e : execStmtD (n + 5) env (.return_ (.prim .bool_or [.var x, r]))
        = (evalExprD (n + 4) env (.prim .bool_or [.var x, r]) >>= fun v => pure (.ret v)) := rfl
    rw [e, runM_bind_ok _ _ p s _ s hp]
    rfl

/-- `if c then return false else return true` is `return (!c)`, as the not-rule
says, from `s`, when `c` is a state-free Bool. -/
theorem not_rule (p : Program) (env : Env) (cond : Expr) (c : Bool) (s : EvalState)
    (n : Nat) (hr : StateFreeBool p env cond c) (hf : 1 ≤ s.fuel) :
    runM (execBlockD (n + 6) env [.if_ cond [.return_ (.lit (.bool false))] [.return_ (.lit (.bool true))]]) p s
        = .ok (.ret (.bool (!c)), { s with fuel := s.fuel - 1 }) ∧
    runM (execBlockD (n + 6) env [.return_ (.prim .bool_not [cond])]) p s
        = .ok (.ret (.bool (!c)), s) := by
  constructor
  · apply block_single_ret (n + 5) p env _ s _ (.bool (!c))
    rw [if_run (n + 3) p env cond _ _ c s hf (hr (n + 4) (by omega) _)]
    cases c
    · have hv := scoped_return (n + 1) p env (.lit (.bool true)) (.bool true) { s with fuel := s.fuel - 1 }
        rfl
      simpa using hv
    · have hv := scoped_return (n + 1) p env (.lit (.bool false)) (.bool false) { s with fuel := s.fuel - 1 }
        rfl
      simpa using hv
  · apply block_single_ret (n + 5) p env _ s s (.bool (!c))
    have hm := mapM_one (evalExprD (n + 3) env) cond p s (.bool c) (hr (n + 3) (by omega) s)
    have hp : runM (evalExprD (n + 4) env (.prim .bool_not [cond])) p s = .ok (.bool (!c), s) := by
      have e : evalExprD (n + 4) env (.prim .bool_not [cond])
          = ([cond].mapM (evalExprD (n + 3) env) >>= fun vs => evalPrim (applyValD (n + 3)) .bool_not vs) := rfl
      rw [e, runM_bind_ok _ _ p s _ s hm]
      rfl
    have e : execStmtD (n + 5) env (.return_ (.prim .bool_not [cond]))
        = (evalExprD (n + 4) env (.prim .bool_not [cond]) >>= fun v => pure (.ret v)) := rfl
    rw [e, runM_bind_ok _ _ p s _ s hp]
    rfl

/-- `if c then return true else return false` is `return c`, as the
return-constant rule says, from `s`, when `c` is a state-free Bool. -/
theorem ret_const_rule (p : Program) (env : Env) (cond : Expr) (c : Bool) (s : EvalState)
    (n : Nat) (hr : StateFreeBool p env cond c) (hf : 1 ≤ s.fuel) :
    runM (execBlockD (n + 6) env [.if_ cond [.return_ (.lit (.bool true))] [.return_ (.lit (.bool false))]]) p s
        = .ok (.ret (.bool c), { s with fuel := s.fuel - 1 }) ∧
    runM (execBlockD (n + 6) env [.return_ cond]) p s
        = .ok (.ret (.bool c), s) := by
  constructor
  · apply block_single_ret (n + 5) p env _ s _ (.bool c)
    rw [if_run (n + 3) p env cond _ _ c s hf (hr (n + 4) (by omega) _)]
    cases c
    · have hv := scoped_return (n + 1) p env (.lit (.bool false)) (.bool false) { s with fuel := s.fuel - 1 }
        rfl
      simpa using hv
    · have hv := scoped_return (n + 1) p env (.lit (.bool true)) (.bool true) { s with fuel := s.fuel - 1 }
        rfl
      simpa using hv
  · apply block_single_ret (n + 5) p env _ s s (.bool c)
    have e : execStmtD (n + 5) env (.return_ cond) = (evalExprD (n + 4) env cond >>= fun v => pure (.ret v)) := rfl
    rw [e, runM_bind_ok _ _ p s _ s (hr (n + 4) (by omega) s)]
    rfl

end Correctness.Passes
