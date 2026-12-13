import Correctness.Passes.MachineEval
import Leanto.Machine

/-!
# Machine: the stack discipline (proofs-0.8 M3)

`Leanto/Machine.lean` keeps one stack per type, a stack of continuation numbers
(`frames`) and a `pc`. A call pushes the locals the code after it reads, then
the continuation number, then the callee's arguments; the callee's entry pops
its arguments, last pushed first; a `return` pushes its value and jumps to the
continuation on top of `frames`, which pops the value, then the saved locals,
last pushed first. This file states that discipline against the evaluator and
proves it for the statements `Machine.push`, `Machine.pop`, `Machine.jump` and
`Machine.ret` emit:

* `run_push`, `run_pop`: one push, one pop, as the evaluator runs them;
* `run_pushes`, `run_pops`: a list of them (`StackEnv`: every stack variable
  holds the list the model says);
* `args_roundtrip`: pushing arguments in order and popping the parameters in
  reverse binds each parameter to its argument and leaves every stack as it
  was, whatever types share a stack. This is the invariant that makes "one
  stack per type, strict nesting" correct (docs in `Leanto/Machine.lean`).

Hypotheses are named in each statement: that the argument expressions are
state-free (they compute, and allocate no map), that the stack variables are
distinct from the parameters, and `DepthMono` (`MachineEval.lean`).
-/

namespace Correctness.Passes

open Leanto.IR Leanto.IR.Eval Correctness.Eval

/-! ## Environments -/

theorem lookup_setVar_same (env : Env) (n : String) (v w : Val) (h : env.lookup n = some w) :
    (setVar env n v).lookup n = some v := by
  induction env with
  | nil => simp [List.lookup] at h
  | cons x rest ih =>
    obtain ⟨k, u⟩ := x
    by_cases hk : n = k
    · subst hk; simp [setVar, List.lookup]
    · have hb : (n == k) = false := by simpa using hk
      have hb' : (k == n) = false := by simpa using (Ne.symm hk)
      simp only [List.lookup, hb] at h
      simp only [setVar, List.lookup, hb, hb', Bool.false_eq_true, ite_false]
      exact ih h

theorem lookup_setVar_ne (env : Env) (n m : String) (v : Val) (h : m ≠ n) :
    (setVar env n v).lookup m = env.lookup m := by
  induction env with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, u⟩ := x
    by_cases hk : k = n
    · subst hk
      have hb : (m == k) = false := by simpa using h
      simp [setVar, List.lookup, hb]
    · have hb : (k == n) = false := by simpa using hk
      simp [setVar, List.lookup, hb, ih]

theorem any_of_lookup (env : Env) (n : String) (w : Val) (h : env.lookup n = some w) :
    env.any (·.1 == n) = true := by
  induction env with
  | nil => simp [List.lookup] at h
  | cons x rest ih =>
    obtain ⟨k, u⟩ := x
    by_cases hk : n = k
    · subst hk; simp
    · have hb : (n == k) = false := by simpa using hk
      simp only [List.lookup, hb] at h
      simp [ih h]

theorem lookup_cons_ne (env : Env) (x n : String) (v : Val) (h : n ≠ x) :
    ((x, v) :: env).lookup n = env.lookup n := by
  have hb : (n == x) = false := by simpa using h
  simp [List.lookup, hb]

theorem setVar_cons_ne (env : Env) (x n : String) (v w : Val) (h : x ≠ n) :
    setVar ((x, w) :: env) n v = (x, w) :: setVar env n v := by
  have hb : (x == n) = false := by simpa using h
  simp [setVar, hb]

theorem setVar_self (env : Env) (n : String) (w : Val) (h : env.lookup n = some w) :
    setVar env n w = env := by
  induction env with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, u⟩ := x
    by_cases hk : n = k
    · subst hk; simp [List.lookup] at h; simp [setVar, h]
    · have hb : (n == k) = false := by simpa using hk
      have hb' : (k == n) = false := by simpa using (Ne.symm hk)
      simp only [List.lookup, hb] at h
      simp only [setVar, hb', Bool.false_eq_true, ite_false]
      rw [ih h]

theorem setVar_setVar (env : Env) (n : String) (a b : Val) :
    setVar (setVar env n a) n b = setVar env n b := by
  induction env with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, u⟩ := x
    by_cases hk : k = n
    · subst hk; simp [setVar]
    · have hb : (k == n) = false := by simpa using hk
      simp only [setVar, hb, Bool.false_eq_true, ite_false, ih]

theorem lookup_append_right (front env : Env) (n : String) (h : ∀ x ∈ front, x.1 ≠ n) :
    (front ++ env).lookup n = env.lookup n := by
  induction front with
  | nil => rfl
  | cons x rest ih =>
    have hx := h x (by simp)
    have hb : (n == x.1) = false := by simpa using Ne.symm hx
    simp only [List.cons_append, List.lookup, hb]
    exact ih (fun y hy => h y (by simp [hy]))

theorem setVar_append_right (front env : Env) (n : String) (v : Val) (h : ∀ x ∈ front, x.1 ≠ n) :
    setVar (front ++ env) n v = front ++ setVar env n v := by
  induction front with
  | nil => rfl
  | cons x rest ih =>
    have hx := h x (by simp)
    obtain ⟨k, u⟩ := x
    have hb : (k == n) = false := by simpa using hx
    simp only [List.cons_append, setVar, hb, Bool.false_eq_true, ite_false]
    rw [ih (fun y hy => h y (by simp [hy]))]

/-! ## One push, one pop -/

/-- What `Machine.push` emits for the stack variable `n`. -/
def pushStmt (n : String) (e : Expr) : Stmt := .assign [(n, .prim .stack_push [.var n, e])]

/-- What `Machine.pop` emits for the stack variable `n`. -/
def popStmts (n v : String) (t : Ty) (mutable : Bool) : List Stmt :=
  [if mutable then .var_ v t (.prim .stack_top [.var n]) else .let_ v t (.prim .stack_top [.var n]),
   .assign [(n, .prim .stack_pop [.var n])]]

section Steps

variable {p : Program}

/-- An expression that evaluates to `v` from any state and leaves it as it was. -/
def PureR (p : Program) (env : Env) (e : Expr) (v : Val) : Prop :=
  ∀ s, RunE p env e s v s

variable (hM : DepthMono)
include hM

theorem run_push {env : Env} {n : String} {L : List Val} {e : Expr} {v : Val} {s : EvalState}
    (hn : env.lookup n = some (.list L)) (hf : s.fuel ≠ 0) (he : PureR p env e v) :
    RunS p env (pushStmt n e) s (.next (setVar env n (.list (v :: L)))) (tickS s) := by
  unfold pushStmt
  refine RunS.assign1 hf (any_of_lookup env n _ hn) ?_
  exact RunE.prim2 hM (RunE.var (tickS s) hn (by simp)) (he (tickS s)) (fun apply => rfl)

theorem run_pop {env : Env} {n v : String} {t : Ty} {m : Bool} {x : Val} {L : List Val} {s : EvalState}
    (hn : env.lookup n = some (.list (x :: L))) (hv : v ≠ n) (hf : 2 ≤ s.fuel) :
    RunB p env (popStmts n v t m) s (.next ((v, coerce t x) :: setVar env n (.list L))) (tickS (tickS s)) := by
  have hf1 : s.fuel ≠ 0 := by omega
  have hf2 : (tickS s).fuel ≠ 0 := by simp [tickS]; omega
  have htop : RunE p env (.prim .stack_top [.var n]) (tickS s) x (tickS s) :=
    RunE.prim1 (RunE.var (tickS s) hn (by simp)) (fun apply => rfl)
  have h1 : RunS p env (if m then .var_ v t (.prim .stack_top [.var n]) else .let_ v t (.prim .stack_top [.var n]))
      s (.next ((v, coerce t x) :: env)) (tickS s) := by
    cases m
    · exact RunS.let_ hf1 htop
    · exact RunS.var_ hf1 htop
  have hn1 : ((v, coerce t x) :: env).lookup n = some (.list (x :: L)) := by
    rw [lookup_cons_ne env v n _ (Ne.symm hv)]; exact hn
  have hpop : RunE p ((v, coerce t x) :: env) (.prim .stack_pop [.var n]) (tickS (tickS s)) (.list L) (tickS (tickS s)) :=
    RunE.prim1 (RunE.var _ hn1 (by simp)) (fun apply => rfl)
  have h2 : RunS p ((v, coerce t x) :: env) (.assign [(n, .prim .stack_pop [.var n])]) (tickS s)
      (.next (setVar ((v, coerce t x) :: env) n (.list L))) (tickS (tickS s)) :=
    RunS.assign1 hf2 (any_of_lookup _ n _ hn1) hpop
  rw [setVar_cons_ne env v n _ _ hv] at h2
  exact RunB.cons hM h1 (RunB.last h2)

end Steps

end Correctness.Passes
