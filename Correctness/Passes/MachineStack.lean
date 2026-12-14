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
  exact RunE.prim2 (op := .stack_push) hM (RunE.var (tickS s) hn (by simp)) (he (tickS s)) (hop := fun apply => rfl)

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

omit hM in
theorem tickS_fuel (s : EvalState) : (tickS s).fuel = s.fuel - 1 := rfl

/-- `k` ticks. -/
def tickN (k : Nat) (s : EvalState) : EvalState := { s with fuel := s.fuel - k }

omit hM in
theorem tickN_succ (k : Nat) (s : EvalState) : tickN (k + 1) s = tickN k (tickS s) := by
  simp only [tickN, tickS]; congr 1; omega

omit hM in
theorem tickN_zero (s : EvalState) : tickN 0 s = s := by simp [tickN]

omit hM in
theorem ok_flow_eq {a b : Flow} {s s' : EvalState} (h : (Except.ok (a, s) : Res Flow) = .ok (b, s')) :
    a = b ∧ s = s' := by
  injection h with h
  injection h with h1 h2
  exact ⟨h1, h2⟩

/-- Appending: a block that ends `next` can be followed by another. -/
theorem RunB.append {env env1 : Env} {b1 b2 : List Stmt} {s s1 s2 : EvalState} {fl : Flow}
    (h1 : RunB p env b1 s (.next env1) s1) (h2 : RunB p env1 b2 s1 fl s2) :
    RunB p env (b1 ++ b2) s fl s2 := by
  induction b1 generalizing env s with
  | nil =>
    obtain ⟨d, hd⟩ := h1
    rw [execBlockD_nil] at hd
    have hd' : (Except.ok (Flow.next env, s) : Res Flow) = .ok (Flow.next env1, s1) := hd
    obtain ⟨h1', rfl⟩ := ok_flow_eq hd'
    injection h1' with h1'
    subst h1'
    simpa using h2
  | cons st rest ih =>
    obtain ⟨d, hd⟩ := h1
    cases d with
    | zero => exact absurd hd (by simp [execBlockD, runM, depthExhausted, failWith]; intro; contradiction)
    | succ d =>
      have hx : execBlockD (d + 1) env (st :: rest) = (execStmtD d env st >>= fun fl => match fl with
          | .next env' => execBlockD d env' rest
          | fl => pure fl) := rfl
      rw [hx] at hd
      obtain ⟨fl1, s', hs1, hd2⟩ := runM_bind_inv _ _ p s _ hd
      cases fl1 with
      | next e' =>
        exact RunB.cons hM ⟨d, hs1⟩ (ih ⟨d, hd2⟩)
      | ret v =>
        have hd2' : (Except.ok (Flow.ret v, s') : Res Flow) = .ok (Flow.next env1, s1) := hd2
        have := (ok_flow_eq hd2').1
        cases this
      | cont e' =>
        have hd2' : (Except.ok (Flow.cont e', s') : Res Flow) = .ok (Flow.next env1, s1) := hd2
        have := (ok_flow_eq hd2').1
        cases this

omit hM in
theorem tickN_add (a b : Nat) (s : EvalState) : tickN a (tickN b s) = tickN (b + a) s := by
  simp only [tickN]; congr 1; omega

omit hM in
theorem tickN_two (s : EvalState) : tickS (tickS s) = tickN 2 s := by
  simp only [tickS, tickN]; congr 1

omit hM in
theorem tickN_one (s : EvalState) : tickS s = tickN 1 s := rfl

end Steps

/-! ## Lists of pushes and pops: the nesting invariant -/

/-- An argument of a call: the stack variable of its type, the parameter that pops
it, that parameter's type, the argument expression, and its value. -/
structure Arg where
  stk : String
  param : String
  ty : Ty
  e : Expr
  v : Val

/-- The list a stack variable holds. -/
def listAt (env : Env) (n : String) : List Val :=
  match env.lookup n with
  | some (.list L) => L
  | _ => []

/-- The environment after pushing the arguments in order. -/
def pushEnv : List Arg → Env → Env
  | [], env => env
  | a :: rest, env => pushEnv rest (setVar env a.stk (.list (a.v :: listAt env a.stk)))

/-- What `jump` emits for the arguments (`Machine.push`, in order). -/
def pushesOf (args : List Arg) : List Stmt := args.map fun a => pushStmt a.stk a.e

/-- What the entry state emits for the parameters (`Machine.pop`, last parameter first). -/
def popsOf (args : List Arg) : List Stmt :=
  args.reverse.flatMap fun a => popStmts a.stk a.param a.ty false

/-- The parameters, bound to their arguments. -/
def bindsOf (args : List Arg) : Env := args.map fun a => (a.param, coerce a.ty a.v)

/-- Every stack variable of `names` holds a list. -/
def Bound (names : List String) (env : Env) : Prop :=
  ∀ n ∈ names, ∃ L, env.lookup n = some (.list L)

theorem bound_set {names : List String} {env : Env} (h : Bound names env) (n : String) (x : List Val) :
    Bound names (setVar env n (.list x)) := by
  intro m hm
  by_cases hmn : m = n
  · subst hmn
    obtain ⟨L, hL⟩ := h m hm
    exact ⟨x, lookup_setVar_same env m _ _ hL⟩
  · obtain ⟨L, hL⟩ := h m hm
    exact ⟨L, by rw [lookup_setVar_ne env n m _ hmn]; exact hL⟩

theorem pushEnv_bound (names : List String) :
    ∀ (args : List Arg) (env : Env), Bound names env → Bound names (pushEnv args env)
  | [], env, h => h
  | a :: rest, env, h => pushEnv_bound names rest _ (bound_set h _ _)

theorem pushEnv_agree (names : List String) :
    ∀ (args : List Arg) (env : Env), (∀ a ∈ args, a.stk ∈ names) →
      ∀ m, m ∉ names → (pushEnv args env).lookup m = env.lookup m
  | [], env, _, m, _ => rfl
  | a :: rest, env, hall, m, hm => by
    have hne : m ≠ a.stk := fun h => hm (h ▸ hall a (by simp))
    simp only [pushEnv]
    rw [pushEnv_agree names rest _ (fun b hb => hall b (by simp [hb])) m hm, lookup_setVar_ne env _ m _ hne]

theorem pushEnv_append (args : List Arg) (a : Arg) (env : Env) :
    pushEnv (args ++ [a]) env =
      setVar (pushEnv args env) a.stk (.list (a.v :: listAt (pushEnv args env) a.stk)) := by
  induction args generalizing env with
  | nil => rfl
  | cons b rest ih => simp only [List.cons_append, pushEnv]; exact ih _

section Lists

variable {p : Program} (hM : DepthMono)
include hM

theorem run_pushes (names : List String) (env0 : Env) :
    ∀ (args : List Arg) (env : Env) (s : EvalState),
      (∀ a ∈ args, a.stk ∈ names) → Bound names env →
      (∀ m, m ∉ names → env.lookup m = env0.lookup m) →
      (∀ a ∈ args, ∀ env', (∀ m, m ∉ names → env'.lookup m = env0.lookup m) → PureR p env' a.e a.v) →
      args.length ≤ s.fuel →
      RunB p env (pushesOf args) s (.next (pushEnv args env)) (tickN args.length s)
  | [], env, s, _, _, _, _, _ => by
    have h0 : tickN ([] : List Arg).length s = s := tickN_zero s
    rw [h0]; exact RunB.nil env s
  | a :: rest, env, s, hall, hb, hag, hpure, hf => by
    obtain ⟨L, hL⟩ := hb a.stk (hall a (by simp))
    have hstep := run_push hM (s := s) hL (by simp at hf; omega) (hpure a (by simp) env hag)
    have hlist : listAt env a.stk = L := by simp [listAt, hL]
    have hb' := bound_set hb a.stk (a.v :: L)
    have hag' : ∀ m, m ∉ names → (setVar env a.stk (.list (a.v :: L))).lookup m = env0.lookup m := by
      intro m hm
      have hne : m ≠ a.stk := fun h => hm (h ▸ hall a (by simp))
      rw [lookup_setVar_ne env _ m _ hne]; exact hag m hm
    have hrest := run_pushes names env0 rest _ (tickS s) (fun b hb => hall b (by simp [hb])) hb' hag'
      (fun b hb => hpure b (by simp [hb])) (by rw [tickS_fuel]; simp at hf; omega)
    have := RunB.cons hM hstep hrest
    simp only [pushesOf, List.map_cons, pushEnv, hlist, List.length_cons]
    rw [tickN_succ]
    exact this

omit hM in
theorem popsOf_append (args : List Arg) (a : Arg) :
    popsOf (args ++ [a]) = popStmts a.stk a.param a.ty false ++ popsOf args := by
  simp [popsOf]

omit hM in
theorem bindsOf_append (args : List Arg) (a : Arg) :
    bindsOf (args ++ [a]) = bindsOf args ++ [(a.param, coerce a.ty a.v)] := by
  simp [bindsOf]

/-- Popping the parameters of the arguments just pushed, last first, binds each parameter
to its argument and puts every stack back as it was. `front` are bindings made since
(by earlier pops). -/
theorem run_pops_aux (names : List String) :
    ∀ (n : Nat) (args : List Arg) (front env : Env) (s : EvalState), args.length = n →
      (∀ a ∈ args, a.stk ∈ names ∧ a.param ∉ names) →
      (∀ x ∈ front, x.1 ∉ names) → Bound names env →
      2 * args.length ≤ s.fuel →
      RunB p (front ++ pushEnv args env) (popsOf args) s (.next (bindsOf args ++ front ++ env))
        (tickN (2 * args.length) s) := by
  intro n
  induction n with
  | zero =>
    intro args front env s hn _ _ _ _
    have hnil : args = [] := List.length_eq_zero_iff.mp hn
    subst hnil
    have h0 : tickN (2 * ([] : List Arg).length) s = s := tickN_zero s
    rw [h0]
    simpa [popsOf, pushEnv, bindsOf] using RunB.nil (front ++ env) s
  | succ n ih =>
    intro args front env s hn hall hfront hb hf
    obtain ⟨args, a, rfl⟩ : ∃ L b, args = L ++ [b] := by
      rcases List.eq_nil_or_concat args with h | ⟨L, b, h⟩
      · subst h; simp at hn
      · exact ⟨L, b, by simpa using h⟩
    have hlen : (args ++ [a]).length = args.length + 1 := by simp
    have hargs : args.length = n := by omega
    have hastk : a.stk ∈ names := (hall a (by simp)).1
    have hapar : a.param ∉ names := (hall a (by simp)).2
    have hbE := pushEnv_bound names args env hb
    obtain ⟨L, hL⟩ := hbE a.stk hastk
    have hlist : listAt (pushEnv args env) a.stk = L := by simp [listAt, hL]
    have hfk : ∀ x ∈ front, x.1 ≠ a.stk := fun x hx h => hfront x hx (h ▸ hastk)
    have hcur : (front ++ pushEnv (args ++ [a]) env).lookup a.stk = some (.list (a.v :: L)) := by
      rw [pushEnv_append, hlist, lookup_append_right front _ _ hfk]
      exact lookup_setVar_same _ _ _ _ hL
    have hf2 : 2 ≤ s.fuel := by rw [hlen] at hf; omega
    have hpop := run_pop hM (p := p) (n := a.stk) (v := a.param) (t := a.ty) (m := false) (x := a.v) (L := L) (s := s) hcur
      (fun h => hapar (by rw [h]; exact hastk)) hf2
    have henv : setVar (front ++ pushEnv (args ++ [a]) env) a.stk (.list L) = front ++ pushEnv args env := by
      rw [pushEnv_append, hlist, setVar_append_right front _ _ _ hfk, setVar_setVar,
        setVar_self _ _ _ hL]
    rw [henv] at hpop
    have hfront' : ∀ x ∈ (a.param, coerce a.ty a.v) :: front, x.1 ∉ names := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hapar
      · exact hfront x hx
    have hrest := ih args ((a.param, coerce a.ty a.v) :: front) env (tickN 2 s) hargs
      (fun b hb => hall b (by simp [hb])) hfront' hb (by simp [tickN]; rw [hlen] at hf; omega)
    have hpop' : RunB p (front ++ pushEnv (args ++ [a]) env) (popStmts a.stk a.param a.ty false) s
        (.next ((a.param, coerce a.ty a.v) :: (front ++ pushEnv args env))) (tickN 2 s) := by
      rw [← tickN_two]; exact hpop
    have hcomb := RunB.append hM hpop' (by simpa using hrest)
    rw [popsOf_append, bindsOf_append]
    have hfin : tickN (2 * args.length) (tickN 2 s) = tickN (2 * (args ++ [a]).length) s := by
      rw [tickN_add]; congr 1 <;> simp [hlen] <;> omega
    rw [← hfin]
    simpa [List.append_assoc] using hcomb

/-- The nesting invariant of the stacks (`Leanto/Machine.lean`, "one stack per type"): pushing
the arguments of a call in order and popping its parameters in reverse, on stack variables
`names` that the parameters are not among, binds each parameter to its (coerced) argument and
leaves every stack, and every other variable, as it was. Whatever the types of the arguments:
two of one type share a stack, and the last pushed is the first popped.

Hypotheses: `DepthMono`; the argument expressions are state-free in any environment that agrees
with `env` outside the stack variables; the fuel covers the `3 * n` statements. -/
theorem args_roundtrip (names : List String) (args : List Arg) (env : Env) (s : EvalState)
    (hall : ∀ a ∈ args, a.stk ∈ names ∧ a.param ∉ names) (hb : Bound names env)
    (hpure : ∀ a ∈ args, ∀ env', (∀ m, m ∉ names → env'.lookup m = env.lookup m) → PureR p env' a.e a.v)
    (hf : 3 * args.length ≤ s.fuel) :
    RunB p env (pushesOf args ++ popsOf args) s (.next (bindsOf args ++ env)) (tickN (3 * args.length) s) := by
  have h1 := run_pushes hM names env args env s (fun a ha => (hall a ha).1) hb (fun _ _ => rfl) hpure
    (by omega)
  have h2 := run_pops_aux hM (p := p) names _ args [] env (tickN args.length s) rfl hall (by simp) hb
    (by simp [tickN]; omega)
  have h3 := RunB.append hM h1 (by simpa using h2)
  rw [tickN_add] at h3
  have : args.length + 2 * args.length = 3 * args.length := by omega
  rw [this] at h3
  simpa using h3

end Lists

/-! ## `Machine.push` and `Machine.pop` emit these statements, with one name per type

The stack of a type is found by `stackFor`, which looks the type up in the table
`GState.stacks` and adds a fresh name when there is none. Types are compared with the
derived `BEq` of `Ty`, which is reflexive (every `t == t` is `true`); `deriving ReflBEq`
does not support nested inductives, so that is the hypothesis `hrefl`, not proved here. -/

open Leanto.IR.Machine

/-- The name of the stack of type `t` in the table. -/
def stackLookup (st : GState) (t : Ty) : Option String :=
  (st.stacks.find? (·.1 == t)).map (·.2)

/-- `st'` has every stack `st` has, under the same name. -/
def Ext (st st' : GState) : Prop := ∀ t n, stackLookup st t = some n → stackLookup st' t = some n

theorem Ext.refl (st : GState) : Ext st st := fun _ _ h => h

theorem Ext.trans {a b c : GState} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := fun t n h => h2 t n (h1 t n h)

theorem fresh_stacks (b : String) (st : GState) : ((fresh b).run st).2.stacks = st.stacks := by
  simp [fresh, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

theorem stackFor_run (hrefl : ∀ t : Ty, (t == t) = true) (st : GState) (t : Ty) :
    ∃ n st', (stackFor t).run st = (n, st') ∧ stackLookup st' t = some n ∧ Ext st st' := by
  by_cases hf : stackLookup st t = none
  · have hfind : st.stacks.find? (·.1 == t) = none := by unfold stackLookup at hf; simpa using hf
    unfold stackFor
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      StateT.run, hfind]
    have hs := fresh_stacks (toString (tyLabel t) ++ toString "Stack") st
    rcases hfr : fresh (toString (tyLabel t) ++ toString "Stack") st with ⟨n, st1⟩
    have hs1 : st1.stacks = st.stacks := by
      have := hs; simp only [StateT.run] at this; rw [hfr] at this; exact this
    refine ⟨n, { st1 with stacks := st1.stacks.push (t, n) }, ?_, ?_, ?_⟩
    · simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure]
    · simp [stackLookup, hs1, Array.find?_push, hfind, hrefl]
    · intro u m hu
      unfold stackLookup at hu ⊢
      cases hfu : st.stacks.find? (·.1 == u) with
      | none => simp [hfu] at hu
      | some x => simp [hfu] at hu; simp [hs1, Array.find?_push, hfu, hu]
  · obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hf
    have hfound : (stackFor t).run st = (n, st) := by
      unfold stackLookup at hn
      unfold stackFor
      cases hf2 : st.stacks.find? (·.1 == t) with
      | none => simp [hf2] at hn
      | some x =>
        rw [hf2] at hn
        simp at hn
        simp [hf2, hn]
        rfl
    exact ⟨n, st, hfound, hn, Ext.refl st⟩

theorem push_run (hrefl : ∀ t : Ty, (t == t) = true) (st : GState) (t : Ty) (e : Expr) :
    ∃ n st', (push t e).run st = (pushStmt n e, st') ∧ stackLookup st' t = some n ∧ Ext st st' := by
  obtain ⟨n, st', hr, hl, hx⟩ := stackFor_run hrefl st t
  refine ⟨n, st', ?_, hl, hx⟩
  simp only [push, bind, StateT.bind, pure, StateT.pure, StateT.run] at hr ⊢
  rw [hr]; rfl

theorem pop_run (hrefl : ∀ t : Ty, (t == t) = true) (st : GState) (v : String) (t : Ty) (m : Bool) :
    ∃ n st', (pop v t m).run st = (popStmts n v t m, st') ∧ stackLookup st' t = some n ∧ Ext st st' := by
  obtain ⟨n, st', hr, hl, hx⟩ := stackFor_run hrefl st t
  refine ⟨n, st', ?_, hl, hx⟩
  simp only [pop, bind, StateT.bind, pure, StateT.pure, StateT.run] at hr ⊢
  rw [hr]; rfl

section Jump

variable {p : Program} (hM : DepthMono)
include hM

omit hM in
/-- `lit k` (`n53_lit`) evaluates to `k`, saturated at `2^53 - 1`. -/
theorem run_lit (env : Env) (k : Nat) (s : EvalState) :
    RunE p env (lit k) s (.nat (Leanto.Nat53.ofNat k).val) s :=
  RunE.prim1 (RunE.lit env (.nat k) s) (fun apply => rfl)

/-- Running the statements of a jump (`Machine.jump`): the arguments pushed in order, then
`pc := g`, then `continue`. The loop restarts with the stacks holding the arguments and `pc`
holding `g`. -/
theorem run_jump (names : List String) (args : List Arg) (pc : String) (g : Nat) (env : Env)
    (s : EvalState) (hall : ∀ a ∈ args, a.stk ∈ names) (hb : Bound names env)
    (hpcn : pc ∉ names) (hpc : ∃ w, env.lookup pc = some w)
    (hpure : ∀ a ∈ args, ∀ env', (∀ m, m ∉ names → env'.lookup m = env.lookup m) → PureR p env' a.e a.v)
    (hf : args.length + 1 ≤ s.fuel) :
    RunB p env (pushesOf args ++ [Stmt.assign [(pc, lit g)], .continue_]) s
      (.cont (setVar (pushEnv args env) pc (.nat (Leanto.Nat53.ofNat g).val)))
      (tickN (args.length + 1) s) := by
  have h1 := run_pushes hM names env args env s hall hb (fun _ _ => rfl) hpure (by omega)
  obtain ⟨w, hw⟩ := hpc
  have hpcE : (pushEnv args env).lookup pc = some w := by
    rw [pushEnv_agree names args env hall pc hpcn]; exact hw
  have hf2 : (tickN args.length s).fuel ≠ 0 := by simp [tickN]; omega
  have h2 : RunS p (pushEnv args env) (.assign [(pc, lit g)]) (tickN args.length s)
      (.next (setVar (pushEnv args env) pc (.nat (Leanto.Nat53.ofNat g).val)))
      (tickS (tickN args.length s)) :=
    RunS.assign1 hf2 (any_of_lookup _ _ _ hpcE) (run_lit _ g _)
  have h3 := RunB.cons hM h2 (RunB.last (RunS.continue_ (p := p) (setVar (pushEnv args env) pc _) _))
  have h4 := RunB.append hM h1 h3
  have hs : tickS (tickN args.length s) = tickN (args.length + 1) s := by
    simp [tickS, tickN, Nat.sub_sub]
  rw [hs] at h4
  exact h4

/-- The statements `ret` emits to go back to the continuation on top of `frames`: push the
value on the stack of the return type, `pc := top frames`, pop `frames`, go round the loop. -/
theorem run_back (n frames pc : String) (v : Expr) (val x : Val) (F L : List Val) (w : Val)
    (env : Env) (s : EvalState)
    (hn : env.lookup n = some (.list L)) (hfr : env.lookup frames = some (.list (x :: F)))
    (hpc : env.lookup pc = some w) (hnf : n ≠ frames) (hnp : n ≠ pc) (hfp : frames ≠ pc)
    (hv : PureR p env v val) (hfuel : 3 ≤ s.fuel) :
    RunB p env [pushStmt n v, .assign [(pc, .prim .stack_top [.var frames])],
        .assign [(frames, .prim .stack_pop [.var frames])], .continue_] s
      (.cont (setVar (setVar (setVar env n (.list (val :: L))) pc x) frames (.list F))) (tickN 3 s) := by
  have h1 := run_push hM (s := s) hn (by omega) hv
  generalize henv1 : setVar env n (.list (val :: L)) = env1 at h1
  have hfr1 : env1.lookup frames = some (.list (x :: F)) := by
    rw [← henv1, lookup_setVar_ne env n frames _ (Ne.symm hnf)]; exact hfr
  have hpc1 : env1.lookup pc = some w := by
    rw [← henv1, lookup_setVar_ne env n pc _ (Ne.symm hnp)]; exact hpc
  have htop : RunE p env1 (.prim .stack_top [.var frames]) (tickS (tickS s)) x (tickS (tickS s)) :=
    RunE.prim1 (RunE.var _ hfr1 (by simp)) (fun apply => rfl)
  have h2 : RunS p env1 (.assign [(pc, .prim .stack_top [.var frames])]) (tickS s)
      (.next (setVar env1 pc x)) (tickS (tickS s)) :=
    RunS.assign1 (by simp [tickS]; omega) (any_of_lookup _ _ _ hpc1) htop
  have hfr2 : (setVar env1 pc x).lookup frames = some (.list (x :: F)) := by
    rw [lookup_setVar_ne env1 pc frames _ hfp]; exact hfr1
  have hpop : RunE p (setVar env1 pc x) (.prim .stack_pop [.var frames]) (tickS (tickS (tickS s))) (.list F) (tickS (tickS (tickS s))) :=
    RunE.prim1 (RunE.var _ hfr2 (by simp)) (fun apply => rfl)
  have h3 : RunS p (setVar env1 pc x) (.assign [(frames, .prim .stack_pop [.var frames])]) (tickS (tickS s))
      (.next (setVar (setVar env1 pc x) frames (.list F))) (tickS (tickS (tickS s))) :=
    RunS.assign1 (by simp [tickS]; omega) (any_of_lookup _ _ _ hfr2) hpop
  have h4 := RunB.cons hM h1 (RunB.cons hM h2 (RunB.cons hM h3
    (RunB.last (RunS.continue_ (p := p) (setVar (setVar env1 pc x) frames (.list F)) _))))
  have hs : tickS (tickS (tickS s)) = tickN 3 s := by simp [tickS, tickN, Nat.sub_sub]
  rw [hs] at h4
  subst henv1
  exact h4

/-- `return v` when no continuation is pending: `if frames is empty then return v else back`
returns `v` (and spends the tick of the `if`). -/
theorem run_ret_empty (frames : String) (v : Expr) (val : Val) (back : List Stmt) (env : Env)
    (s : EvalState) (hfr : env.lookup frames = some (.list [])) (hv : PureR p env v val)
    (hfuel : 1 ≤ s.fuel) :
    RunB p env [.if_ (.prim .list_is_empty [.var frames]) [.return_ v] back] s (.ret val) (tickN 1 s) := by
  have hc : RunE p env (.prim .list_is_empty [.var frames]) (tickS s) (.bool true) (tickS s) :=
    RunE.prim1 (RunE.var _ hfr (by simp)) (fun apply => rfl)
  have hbr : RunScoped p env env [.return_ v] (tickS s) (.ret val) (tickS s) := by
    have := RunScoped.of_block (outer := env) (RunB.last (RunS.return_ (hv (tickS s))))
    simpa [trimFlow] using this
  exact RunB.last (RunS.if_ hM (b := true) (by omega) hc hbr)

end Jump

/-- The name `stackLookup` gives (`""` for a type with no stack yet). -/
def nameOf (st : GState) (t : Ty) : String := (stackLookup st t).getD ""

theorem nameOf_ext {st st' : GState} (h : Ext st st') {t : Ty} {n : String}
    (hl : stackLookup st t = some n) : nameOf st' t = n := by
  simp [nameOf, h t n hl]

/-- The pushes `jump` emits: `push t a` for each parameter's type and argument, in order. Their
names are the final table's, whatever the intermediate tables were. -/
def pushOf : (String × Ty) × Expr → GM Stmt
  | ((_, t), a) => push t a

theorem mapM_push_run (hrefl : ∀ t : Ty, (t == t) = true) :
    ∀ (xs : List ((String × Ty) × Expr)) (st : GState),
      ∃ st', (xs.mapM pushOf).run st =
          (xs.map (fun x => pushStmt (nameOf st' x.1.2) x.2), st') ∧ Ext st st' ∧
        ∀ x ∈ xs, ∃ n, stackLookup st' x.1.2 = some n
  | [], st => ⟨st, rfl, Ext.refl st, by simp⟩
  | ((q, t), a) :: rest, st => by
    obtain ⟨n, st1, hr1, hl1, hx1⟩ := push_run hrefl st t a
    obtain ⟨st', hr2, hx2, hall⟩ := mapM_push_run hrefl rest st1
    refine ⟨st', ?_, hx1.trans hx2, ?_⟩
    · simp only [List.mapM_cons, pushOf, bind, StateT.bind, pure, StateT.pure, StateT.run] at hr1 hr2 ⊢
      rw [hr1]
      simp only []
      rw [hr2]
      simp only [List.map_cons, nameOf_ext hx2 hl1]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨n, hx2 _ _ hl1⟩
      · exact hall x hx

/-- A jump to a member, in a machine with a `pc`: push the arguments (each on the stack of its
parameter's type), set `pc`, go round the loop. -/
theorem jump_run (hrefl : ∀ t : Ty, (t == t) = true) (c : Ctx) (g : Nat) (args : List Expr)
    (st : GState) (hs : c.single = false) :
    ∃ st', (jump c g args).run st =
      (((c.members[g]!.params.zip args).map fun x => pushStmt (nameOf st' x.1.2) x.2) ++
        [Stmt.assign [(c.pc, lit g)], .continue_], st') ∧ Ext st st' := by
  obtain ⟨st', hr, hx, _⟩ := mapM_push_run hrefl (c.members[g]!.params.zip args) st
  refine ⟨st', ?_, hx⟩
  have hj : jump c g args = ((c.members[g]!.params.zip args).mapM pushOf >>= fun pushes =>
      pure (pushes ++ [Stmt.assign [(c.pc, lit g)], Stmt.continue_])) := by
    simp [jump, hs]
    rfl
  rw [hj]
  simp only [bind, StateT.bind, pure, StateT.pure, StateT.run] at hr ⊢
  rw [hr]

end Correctness.Passes
