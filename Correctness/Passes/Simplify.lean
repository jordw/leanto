import Correctness.Eval.Fuel
import Leanto.IR.Simplify

/-!
# Simplify preserves meaning (proposals/proofs-0.8.md, M3)

`Leanto/IR/Simplify.lean` rewrites Core IR. Its rules are proved here against
the total evaluator (`Leanto/IR/Eval.lean`), one rule at a time, in the form
the pass applies them: a block before, the block after, run from the same state.

A rule that moves a Bool operand past a branch (`if x then r else x` becomes
`x && r`, `if x then x else r` becomes `x || r`) evaluates `r` where the
original did not only when `x` does not decide the result: Lean's `&&` and
`||` are lazy in their second argument, and so is the evaluator's `bool_and`
and `bool_or` (Leanto/IR/Eval.lean, "Short-circuit"). So `and_rule` and
`or_rule` need no hypothesis about `r`'s state, only that `r` is Bool-valued
where it returns and the original does not run out of fuel. Both rest on
`ProbeZero` (Correctness/Eval/Fuel.lean), the one fuel-monotonicity hypothesis
M1 leaves open.

The rules `not_rule` and `ret_const_rule` evaluate their condition in both
forms, so they still take `StateFreeBool`, stated for the condition: it is
the hypothesis that the condition's value does not depend on the state.

The rules that rewrite a branch to a value (`if c then return false else
return true` to `return (!c)`, `if c then return true else return false` to
`return c`) evaluate the condition once in both, under the same hypothesis.

Every conclusion has the same shape: the rewritten block, run from `s`,
returns the same flow as the original, run from `s`, with one unit more fuel
(the `tick` of the `if` that the rule removes). Fuel is the only state the
rules change.

Not proved here: the pass as a whole (its traversal `simpBool`, `inlineTemps`
and `dropDead`), `not_rule` and `ret_const_rule` without `StateFreeBool`. See
the module's end and docs/findings.md.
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

/-- The result of a block that is one `return e`: the value of `e`, returned at
once (`execBlockD (d+2)` runs `execStmtD (d+1)` on the `return`, which evaluates
`e` at depth `d`). -/
def retRes : Res Val → Res Flow
  | .ok (w, t) => .ok (.ret w, t)
  | .error err => .error err

theorem block_return_run (d : Nat) (p : Program) (env : Env) (e : Expr) (s : EvalState) :
    runM (execBlockD (d + 2) env [.return_ e]) p s = retRes (runM (evalExprD d env e) p s) := by
  have e1 : execBlockD (d + 2) env [.return_ e] = (execStmtD (d + 1) env (.return_ e) >>= fun fl =>
      match fl with
      | .next env' => execBlockD d env' []
      | fl => pure fl) := by unfold execBlockD; rfl
  have e2 : execStmtD (d + 1) env (.return_ e) = (evalExprD d env e >>= fun v => pure (.ret v)) := rfl
  have hm : runM (execStmtD (d + 1) env (.return_ e)) p s = retRes (runM (evalExprD d env e) p s) := by
    rw [e2]
    cases h : runM (evalExprD d env e) p s with
    | error err => exact runM_bind_error _ _ p s err h
    | ok r =>
      obtain ⟨w, t⟩ := r
      rw [runM_bind_ok _ _ p s w t h]
      rfl
  rw [e1]
  cases h : runM (evalExprD d env e) p s with
  | error err =>
    rw [runM_bind_error _ _ p s err (by rw [hm, h]; rfl)]
    rfl
  | ok r =>
    obtain ⟨w, t⟩ := r
    rw [runM_bind_ok _ _ p s (Flow.ret w) t (by rw [hm, h]; rfl)]
    rfl

/-- A scoped block that is one `return e` (`scopedBlockD (k+3)`): the same
result as the return, its scope dropped (a return leaves no bindings). -/
theorem scoped_return_run (k : Nat) (p : Program) (env : Env) (e : Expr) (s : EvalState) :
    runM (scopedBlockD (k + 3) env env [.return_ e]) p s = retRes (runM (evalExprD k env e) p s) := by
  have e0 : scopedBlockD (k + 3) env env [.return_ e] = (execBlockD (k + 2) env [.return_ e] >>= fun fl =>
      match fl with
      | .next e' => pure (.next (e'.drop (e'.length - env.length)))
      | .cont e' => pure (.cont (e'.drop (e'.length - env.length)))
      | .ret v => pure (.ret v)) := rfl
  rw [e0]
  cases h : runM (evalExprD k env e) p s with
  | error err =>
    rw [runM_bind_error _ _ p s err (by rw [block_return_run, h]; rfl)]
    rfl
  | ok r =>
    obtain ⟨w, t⟩ := r
    rw [runM_bind_ok _ _ p s (Flow.ret w) t (by rw [block_return_run, h]; rfl)]
    rfl

/-- A block that is one statement returning `retRes R0` (`execBlockD (d+1)`
runs the statement, then ends with its `return`). -/
theorem block_single_retRes (d : Nat) (p : Program) (env : Env) (st : Stmt) (s : EvalState)
    (R0 : Res Val) (h : runM (execStmtD d env st) p s = retRes R0) :
    runM (execBlockD (d + 1) env [st]) p s = retRes R0 := by
  have e1 : execBlockD (d + 1) env [st] = (execStmtD d env st >>= fun fl =>
      match fl with
      | .next env' => execBlockD d env' []
      | fl => pure fl) := rfl
  rw [e1]
  cases R0 with
  | error err => exact runM_bind_error _ _ p s err h
  | ok r =>
    obtain ⟨w, t⟩ := r
    exact runM_bind_ok _ _ p s (Flow.ret w) t h

/-- `shiftS` undoes one tick: from `s` with one unit less, shifted back. -/
theorem shift_back (s : EvalState) (hf : 1 ≤ s.fuel) :
    shiftS { s with fuel := s.fuel - 1 } 1 = s := by
  simp only [shiftS]
  rw [show s.fuel - 1 + 1 = s.fuel by omega]

/-- The fuel shift of an operand: run from one unit less fuel (the `tick` a rule
removes), its result is its result from `s` with one unit more fuel. Any depth
at least `k` gives it (`GoodAt` of `Inv`, Fuel.lean). Conditional on
`ProbeZero`, as every fuel-monotonicity result is. -/
theorem eval_shift (hZ : ProbeZero) (p : Program) (env : Env) (r : Expr) (s : EvalState)
    (k k' : Nat) (hk : k ≤ k') (hf : 1 ≤ s.fuel)
    (hNF : NF (runM (evalExprD k env r) p { s with fuel := s.fuel - 1 })) :
    runM (evalExprD k' env r) p s = shiftR (runM (evalExprD k env r) p { s with fuel := s.fuel - 1 }) 1 := by
  have hI : Inv k := inv_all hZ k
  obtain ⟨hE, -, -, -, -, -, -, -⟩ := hI
  have hG := hE env r k k' p { s with fuel := s.fuel - 1 } 1 (Nat.le_refl k) hk hNF
  rw [shift_back s hf] at hG
  exact hG

/-- `if x then return r else return x` evaluates as the and-rule says, from `s`:
the rewritten `return (x && r)` leaves the same flow with one unit more fuel
(the `tick` of the `if` the rule removes). Lean's `&&` is lazy in `r`, and so
is the evaluator's `bool_and`, so `r` runs exactly when the original runs it:
no state-freeness of `r` is needed. Hypotheses: `x` is the Bool `b`; `r` is
Bool-valued wherever it returns (`hB`); the original does not run out of fuel
(`hNF`). -/
theorem and_rule (hZ : ProbeZero) (p : Program) (env : Env) (x : String) (r : Expr) (b : Bool)
    (s : EvalState) (n : Nat) (hx : env.lookup x = some (.bool b)) (hf : 1 ≤ s.fuel)
    (hB : ∀ v t, runM (evalExprD (n + 1) env r) p { s with fuel := s.fuel - 1 } = .ok (v, t) → ∃ c, v = .bool c)
    (hNF : NF (runM (execBlockD (n + 6) env [.if_ (.var x) [.return_ r] [.return_ (.var x)]]) p s)) :
    runM (execBlockD (n + 6) env [.return_ (.prim .bool_and [.var x, r])]) p s
        = shiftR (runM (execBlockD (n + 6) env [.if_ (.var x) [.return_ r] [.return_ (.var x)]]) p s) 1 := by
  have hc : runM (evalExprD (n + 4) env (.var x)) p { s with fuel := s.fuel - 1 }
      = .ok (.bool b, { s with fuel := s.fuel - 1 }) := var_bool (n + 3) p env x b _ hx
  have hV : runM (evalExprD (n + 3) env (.var x)) p s = .ok (.bool b, s) := var_bool (n + 2) p env x b s hx
  -- the lazy `&&`, in the do-notation shape `Leanto/IR/Eval.lean` gives `bool_and`
  have eAnd : evalExprD (n + 4) env (.prim .bool_and [.var x, r]) = (do
      if (← boolOf (← evalExprD (n + 3) env (.var x))) then pure (.bool (← boolOf (← evalExprD (n + 3) env r)))
      else pure (.bool false)) := rfl
  rw [block_return_run (n + 4) p env _ s]
  cases b with
  | false =>
    have hI : runM (execStmtD (n + 5) env (.if_ (.var x) [.return_ r] [.return_ (.var x)])) p s
        = retRes (runM (evalExprD (n + 1) env (.var x)) p { s with fuel := s.fuel - 1 }) := by
      rw [if_run (n + 3) p env (.var x) _ _ false s hf hc]
      exact scoped_return_run (n + 1) p env (.var x) _
    have hO : runM (execBlockD (n + 6) env [.if_ (.var x) [.return_ r] [.return_ (.var x)]]) p s
        = .ok (.ret (.bool false), { s with fuel := s.fuel - 1 }) := by
      rw [block_single_retRes (n + 5) p env _ s _ hI, var_bool n p env x false _ hx]
      rfl
    have hF : runM (evalExprD (n + 4) env (.prim .bool_and [.var x, r])) p s = .ok (.bool false, s) := by
      rw [eAnd, runM_bind_ok _ _ p s (.bool false) s hV]
      rfl
    rw [hO, hF]
    simp only [retRes, shiftR, shift_back s hf]
  | true =>
    have hI : runM (execStmtD (n + 5) env (.if_ (.var x) [.return_ r] [.return_ (.var x)])) p s
        = retRes (runM (evalExprD (n + 1) env r) p { s with fuel := s.fuel - 1 }) := by
      rw [if_run (n + 3) p env (.var x) _ _ true s hf hc]
      exact scoped_return_run (n + 1) p env r _
    have hO : runM (execBlockD (n + 6) env [.if_ (.var x) [.return_ r] [.return_ (.var x)]]) p s
        = retRes (runM (evalExprD (n + 1) env r) p { s with fuel := s.fuel - 1 }) :=
      block_single_retRes (n + 5) p env _ s _ hI
    have hN : NF (runM (evalExprD (n + 1) env r) p { s with fuel := s.fuel - 1 }) := by
      intro e he hfault
      apply hNF e _ hfault
      rw [hO, he]
      rfl
    have hS := eval_shift hZ p env r s (n + 1) (n + 3) (by omega) hf hN
    have hP : runM (evalExprD (n + 4) env (.prim .bool_and [.var x, r])) p s
        = runM (evalExprD (n + 3) env r >>= fun v => boolOf v >>= fun t => pure (.bool t)) p s := by
      rw [eAnd, runM_bind_ok _ _ p s (.bool true) s hV]
      rfl
    rw [hO, hP]
    cases hR : runM (evalExprD (n + 1) env r) p { s with fuel := s.fuel - 1 } with
    | error err =>
      have hS' : runM (evalExprD (n + 3) env r) p s = .error err := by
        rw [hS, hR]
        rfl
      rw [runM_bind_error _ _ p s err hS']
      rfl
    | ok rv =>
      obtain ⟨v, t⟩ := rv
      obtain ⟨c, rfl⟩ := hB v t hR
      have hS' : runM (evalExprD (n + 3) env r) p s = .ok (.bool c, shiftS t 1) := by
        rw [hS, hR]
        rfl
      rw [runM_bind_ok _ _ p s (.bool c) (shiftS t 1) hS']
      rfl

/-- `if x then return x else return r` is `return (x || r)`, as the or-rule says,
from `s`: the same flow with one unit more fuel. `||` is lazy in `r`, as is the
evaluator's `bool_or`; see `and_rule`. -/
theorem or_rule (hZ : ProbeZero) (p : Program) (env : Env) (x : String) (r : Expr) (b : Bool)
    (s : EvalState) (n : Nat) (hx : env.lookup x = some (.bool b)) (hf : 1 ≤ s.fuel)
    (hB : ∀ v t, runM (evalExprD (n + 1) env r) p { s with fuel := s.fuel - 1 } = .ok (v, t) → ∃ c, v = .bool c)
    (hNF : NF (runM (execBlockD (n + 6) env [.if_ (.var x) [.return_ (.var x)] [.return_ r]]) p s)) :
    runM (execBlockD (n + 6) env [.return_ (.prim .bool_or [.var x, r])]) p s
        = shiftR (runM (execBlockD (n + 6) env [.if_ (.var x) [.return_ (.var x)] [.return_ r]]) p s) 1 := by
  have hc : runM (evalExprD (n + 4) env (.var x)) p { s with fuel := s.fuel - 1 }
      = .ok (.bool b, { s with fuel := s.fuel - 1 }) := var_bool (n + 3) p env x b _ hx
  have hV : runM (evalExprD (n + 3) env (.var x)) p s = .ok (.bool b, s) := var_bool (n + 2) p env x b s hx
  -- the lazy `||`, in the do-notation shape `Leanto/IR/Eval.lean` gives `bool_or`
  have eOr : evalExprD (n + 4) env (.prim .bool_or [.var x, r]) = (do
      if (← boolOf (← evalExprD (n + 3) env (.var x))) then pure (.bool true)
      else pure (.bool (← boolOf (← evalExprD (n + 3) env r)))) := rfl
  rw [block_return_run (n + 4) p env _ s]
  cases b with
  | true =>
    have hI : runM (execStmtD (n + 5) env (.if_ (.var x) [.return_ (.var x)] [.return_ r])) p s
        = retRes (runM (evalExprD (n + 1) env (.var x)) p { s with fuel := s.fuel - 1 }) := by
      rw [if_run (n + 3) p env (.var x) _ _ true s hf hc]
      exact scoped_return_run (n + 1) p env (.var x) _
    have hO : runM (execBlockD (n + 6) env [.if_ (.var x) [.return_ (.var x)] [.return_ r]]) p s
        = .ok (.ret (.bool true), { s with fuel := s.fuel - 1 }) := by
      rw [block_single_retRes (n + 5) p env _ s _ hI, var_bool n p env x true _ hx]
      rfl
    have hF : runM (evalExprD (n + 4) env (.prim .bool_or [.var x, r])) p s = .ok (.bool true, s) := by
      rw [eOr, runM_bind_ok _ _ p s (.bool true) s hV]
      rfl
    rw [hO, hF]
    simp only [retRes, shiftR, shift_back s hf]
  | false =>
    have hI : runM (execStmtD (n + 5) env (.if_ (.var x) [.return_ (.var x)] [.return_ r])) p s
        = retRes (runM (evalExprD (n + 1) env r) p { s with fuel := s.fuel - 1 }) := by
      rw [if_run (n + 3) p env (.var x) _ _ false s hf hc]
      exact scoped_return_run (n + 1) p env r _
    have hO : runM (execBlockD (n + 6) env [.if_ (.var x) [.return_ (.var x)] [.return_ r]]) p s
        = retRes (runM (evalExprD (n + 1) env r) p { s with fuel := s.fuel - 1 }) :=
      block_single_retRes (n + 5) p env _ s _ hI
    have hN : NF (runM (evalExprD (n + 1) env r) p { s with fuel := s.fuel - 1 }) := by
      intro e he hfault
      apply hNF e _ hfault
      rw [hO, he]
      rfl
    have hS := eval_shift hZ p env r s (n + 1) (n + 3) (by omega) hf hN
    have hP : runM (evalExprD (n + 4) env (.prim .bool_or [.var x, r])) p s
        = runM (evalExprD (n + 3) env r >>= fun v => boolOf v >>= fun t => pure (.bool t)) p s := by
      rw [eOr, runM_bind_ok _ _ p s (.bool false) s hV]
      rfl
    rw [hO, hP]
    cases hR : runM (evalExprD (n + 1) env r) p { s with fuel := s.fuel - 1 } with
    | error err =>
      have hS' : runM (evalExprD (n + 3) env r) p s = .error err := by
        rw [hS, hR]
        rfl
      rw [runM_bind_error _ _ p s err hS']
      rfl
    | ok rv =>
      obtain ⟨v, t⟩ := rv
      obtain ⟨c, rfl⟩ := hB v t hR
      have hS' : runM (evalExprD (n + 3) env r) p s = .ok (.bool c, shiftS t 1) := by
        rw [hS, hR]
        rfl
      rw [runM_bind_ok _ _ p s (.bool c) (shiftS t 1) hS']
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
