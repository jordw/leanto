import Correctness.Passes.UnrecurseLoop

/-!
# Unrecurse: a fuel-free big-step semantics of call-free code

`Ex lay g o` says that the goal `g` (an expression, a list of them, the fields of a
structure, a statement, a block or a loop, each in an environment) evaluates to `o`, with
no fuel and no depth: the evaluator of `Leanto/IR/Eval.lean` read as rules. It covers the
code `Unrecurse` builds (no call, no closure), so a primitive is used only through its
value (`PrimV`: the same from every state, program of the layouts and closure callback).

`ex_den` turns a derivation into a run of the evaluator (`PE` for expressions, `Runs` for
statements: from every state with enough fuel, in every program of the layouts, at every
large enough depth). The proofs of the pass reason on derivations, where no fuel is
counted, and use `ex_den` once at the end.

`DD v`: the value `v` has no `undef` inside (the input values of a call are such: `undef`
is the value of a `declare`d name before it is assigned, not a Lean value).
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-! ## Values without `undef` -/

/-- A value with no `undef` in it. A closure's environment is not looked into: the code
this file is about builds no closure. -/
inductive DD : Val → Prop
  | nat (n : Nat) : DD (.nat n)
  | int (i : Int) : DD (.int i)
  | uint (b n : Nat) : DD (.uint b n)
  | sint (b : Nat) (i : Int) : DD (.sint b i)
  | float (x : Float) : DD (.float x)
  | bool (b : Bool) : DD (.bool b)
  | str (s : String) : DD (.str s)
  | char (c : Char) : DD (.char c)
  | unit : DD .unit
  | list (xs : List Val) : (∀ v ∈ xs, DD v) → DD (.list xs)
  | array (xs : Array Val) : (∀ v ∈ xs.toList, DD v) → DD (.array xs)
  | opt (o : Option Val) : (∀ v, o = some v → DD v) → DD (.opt o)
  | exc (e : Except Val Val) : (∀ v, (e = .error v ∨ e = .ok v) → DD v) → DD (.exc e)
  | prod (a b : Val) : DD a → DD b → DD (.prod a b)
  | map (h : Nat) : DD (.map h)
  | tmap (h : Nat) : DD (.tmap h)
  | rec_ (ty : Lean.Name) (c : String) (fs : List (String × Val)) : (∀ p ∈ fs, DD p.2) → DD (.rec_ ty c fs)
  | fn (ps : List (String × Ty)) (r : Ty) (b : List Stmt) (env : List (String × Val)) : DD (.fn ps r b env)

theorem DD.ne_undef {v : Val} (h : DD v) : v ≠ .undef := by
  cases h <;> simp

/-- Every binding of the environment has a value with no `undef` in it. -/
def EnvDD (E : Env) : Prop := ∀ p ∈ E, DD p.2

theorem coerce_DD (t : Ty) (v : Val) (h : DD v) : DD (coerce t v) := by
  cases t <;> cases v <;> simp only [coerce] <;> first
    | exact h
    | (cases h; constructor; assumption)
    | constructor
    | (cases h; constructor; simpa using ‹_›)

/-! ## The rules -/

/-- What is evaluated: an expression, a list of them, named fields, a statement, a block, a
loop, each in its environment. -/
inductive G where
  | e (E : Env) (x : Expr)
  | l (E : Env) (xs : List Expr)
  | f (E : Env) (xs : List (String × Expr))
  | s (E : Env) (st : Stmt)
  | b (E : Env) (bl : List Stmt)
  | lp (E : Env) (body : List Stmt)

/-- What it evaluates to. -/
inductive O where
  | v (x : Val)
  | vs (xs : List Val)
  | fs (xs : List (String × Val))
  | fl (f : Flow)

/-- The value of a primitive on `xs`: the same from every state, in every program of the
layouts `lay`, whatever closure callback it is given. -/
def PrimV (lay : Layouts) (op : Prim) (xs : List Val) (x : Val) : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (q : Program) (s : EvalState), q.layouts = lay →
    runM (evalPrim ap op xs) q s = .ok (x, s)

/-- The bindings of a `match` arm, as the evaluator's `foldlM` makes them. -/
def bindArms (fs : List (String × Val)) : List (String × String) → Env → Option Env
  | [], env => some env
  | (f, l) :: bs, env => match fs.lookup f with
    | some v => bindArms fs bs ((l, v) :: env)
    | none => none

/-- The arm a `match` takes for the constructor `c`. -/
def findArm (arms : List Arm) (c : String) : Option Arm :=
  arms.find? (fun | .mk ctor _ _ => ctor == c)

inductive Ex (lay : Layouts) : G → O → Prop
  | var {E : Env} {n : String} {v : Val} : E.lookup n = some v → v ≠ .undef →
      Ex lay (.e E (.var n)) (.v v)
  | lit {E : Env} {l : Lit} : Ex lay (.e E (.lit l)) (.v (litVal l))
  | prim {E : Env} {op : Prim} {as : List Expr} {xs : List Val} {x : Val} : Strict op as →
      Ex lay (.l E as) (.vs xs) → PrimV lay op xs x → ((∀ y ∈ xs, DD y) → DD x) →
      Ex lay (.e E (.prim op as)) (.v x)
  | and_t {E : Env} {a b : Expr} {v : Bool} : Ex lay (.e E a) (.v (.bool true)) →
      Ex lay (.e E b) (.v (.bool v)) → Ex lay (.e E (.prim .bool_and [a, b])) (.v (.bool v))
  | and_f {E : Env} {a b : Expr} : Ex lay (.e E a) (.v (.bool false)) →
      Ex lay (.e E (.prim .bool_and [a, b])) (.v (.bool false))
  | or_t {E : Env} {a b : Expr} : Ex lay (.e E a) (.v (.bool true)) →
      Ex lay (.e E (.prim .bool_or [a, b])) (.v (.bool true))
  | or_f {E : Env} {a b : Expr} {v : Bool} : Ex lay (.e E a) (.v (.bool false)) →
      Ex lay (.e E b) (.v (.bool v)) → Ex lay (.e E (.prim .bool_or [a, b])) (.v (.bool v))
  | field {E : Env} {e : Expr} {f : String} {v w : Val} : Ex lay (.e E e) (.v v) →
      fieldOf v f = pure w → Ex lay (.e E (.field e f)) (.v w)
  | construct {E : Env} {ty : Lean.Name} {c : String} {as : List (String × Expr)}
      {vs : List (String × Val)} : Ex lay (.f E as) (.fs vs) →
      Ex lay (.e E (.construct ty c as)) (.v (.rec_ ty c vs))
  | lnil {E : Env} : Ex lay (.l E []) (.vs [])
  | lcons {E : Env} {a : Expr} {as : List Expr} {x : Val} {xs : List Val} :
      Ex lay (.e E a) (.v x) → Ex lay (.l E as) (.vs xs) → Ex lay (.l E (a :: as)) (.vs (x :: xs))
  | fnil {E : Env} : Ex lay (.f E []) (.fs [])
  | fcons {E : Env} {n : String} {a : Expr} {as : List (String × Expr)} {x : Val}
      {xs : List (String × Val)} : Ex lay (.e E a) (.v x) → Ex lay (.f E as) (.fs xs) →
      Ex lay (.f E ((n, a) :: as)) (.fs ((n, x) :: xs))
  | let_ {E : Env} {n : String} {t : Ty} {e : Expr} {x : Val} : Ex lay (.e E e) (.v x) →
      Ex lay (.s E (.let_ n t e)) (.fl (.next ((n, coerce t x) :: E)))
  | var_ {E : Env} {n : String} {t : Ty} {e : Expr} {x : Val} : Ex lay (.e E e) (.v x) →
      Ex lay (.s E (.var_ n t e)) (.fl (.next ((n, coerce t x) :: E)))
  | declare {E : Env} {n : String} {t : Ty} :
      Ex lay (.s E (.declare n t)) (.fl (.next ((n, .undef) :: E)))
  | assign {E : Env} {ts : List (String × Expr)} {vs : List (String × Val)} :
      Ex lay (.f E ts) (.fs vs) → (∀ nv ∈ vs, nv.1 ∈ E.map (·.1)) →
      Ex lay (.s E (.assign ts)) (.fl (.next (assignAll E vs)))
  | if_t {E : Env} {c : Expr} {t e : List Stmt} {fl : Flow} : Ex lay (.e E c) (.v (.bool true)) →
      Ex lay (.b E t) (.fl fl) → Ex lay (.s E (.if_ c t e)) (.fl (trimFlow E fl))
  | if_f {E : Env} {c : Expr} {t e : List Stmt} {fl : Flow} : Ex lay (.e E c) (.v (.bool false)) →
      Ex lay (.b E e) (.fl fl) → Ex lay (.s E (.if_ c t e)) (.fl (trimFlow E fl))
  | match_arm {E : Env} {sc : Expr} {ty : Ty} {arms : List Arm} {d : Option (List Stmt)} {v : Val}
      {c c' : String} {fs : List (String × Val)} {binds : List (String × String)}
      {body : List Stmt} {E' : Env} {fl : Flow} : Ex lay (.e E sc) (.v v) →
      ctorOf v = pure (c, fs) → findArm arms c = some (.mk c' binds body) →
      bindArms fs binds E = some E' → Ex lay (.b E' body) (.fl fl) →
      Ex lay (.s E (.match_ sc ty arms d)) (.fl (trimFlow E fl))
  | match_dflt {E : Env} {sc : Expr} {ty : Ty} {arms : List Arm} {b : List Stmt} {v : Val}
      {c : String} {fs : List (String × Val)} {fl : Flow} : Ex lay (.e E sc) (.v v) →
      ctorOf v = pure (c, fs) → findArm arms c = none → Ex lay (.b E b) (.fl fl) →
      Ex lay (.s E (.match_ sc ty arms (some b))) (.fl (trimFlow E fl))
  | loop {E : Env} {body : List Stmt} {r : Flow} : Ex lay (.lp E body) (.fl r) →
      Ex lay (.s E (.loop body)) (.fl r)
  | cont {E : Env} : Ex lay (.s E .continue_) (.fl (.cont E))
  | ret {E : Env} {e : Expr} {x : Val} : Ex lay (.e E e) (.v x) →
      Ex lay (.s E (.return_ e)) (.fl (.ret x))
  | bnil {E : Env} : Ex lay (.b E []) (.fl (.next E))
  | bnext {E E' : Env} {st : Stmt} {rest : List Stmt} {fl : Flow} :
      Ex lay (.s E st) (.fl (.next E')) → Ex lay (.b E' rest) (.fl fl) →
      Ex lay (.b E (st :: rest)) (.fl fl)
  | bstop {E : Env} {st : Stmt} {rest : List Stmt} {fl : Flow} : Ex lay (.s E st) (.fl fl) →
      (∀ e, fl ≠ .next e) → Ex lay (.b E (st :: rest)) (.fl fl)
  | lp_ret {E : Env} {body : List Stmt} {fl : Flow} {v : Val} : Ex lay (.b E body) (.fl fl) →
      trimFlow E fl = .ret v → Ex lay (.lp E body) (.fl (.ret v))
  | lp_next {E e : Env} {body : List Stmt} {fl r : Flow} : Ex lay (.b E body) (.fl fl) →
      (trimFlow E fl = .next e ∨ trimFlow E fl = .cont e) → Ex lay (.lp e body) (.fl r) →
      Ex lay (.lp E body) (.fl r)

/-! ## What a derivation means for the evaluator (`ex_den`, in `UnrecurseDen.lean`) -/

/-- The evaluation of named fields, as `construct` and `assign` run it. -/
def evPair (d : Nat) (E : Env) (p : String × Expr) : EvalM (String × Val) := do
  pure (p.1, ← evalExprD d E p.2)

/-- The fields evaluate to `vs` from every state, program of the layouts, large depth. -/
def PEF (lay : Layouts) (E : Env) (fs : List (String × Expr)) (vs : List (String × Val)) : Prop :=
  ∃ D, ∀ d, D ≤ d → ∀ (q : Program) (s : EvalState), q.layouts = lay →
    runM (fs.mapM (evPair d E)) q s = .ok (vs, s)

/-- What a derivation says of the evaluator, goal by goal. -/
def Den (lay : Layouts) : G → O → Prop
  | .e E x, .v v => PE lay E x v
  | .l E xs, .vs vs => PEL lay E xs vs
  | .f E xs, .fs vs => PEF lay E xs vs
  | .s E st, .fl fl => ∃ T, Runs lay (fun d => execStmtD d E st) T fl
  | .b E bl, .fl fl => ∃ T, Runs lay (fun d => execBlockD d E bl) T fl
  | .lp E body, .fl fl => ∃ T, Runs lay (fun d => runLoopD d E body) T fl
  | _, _ => True

/-! ## Call-free code (`ex_of_run`, in `UnrecurseSound.lean`) -/

/-- A primitive that computes from its arguments alone: wherever it succeeds, it leaves the
state as it was, its value is its value from every state, program of the same layouts and
closure callback, and it has no `undef` in it when its arguments have none. -/
def PrimPure (op : Prim) : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (xs : List Val) (q : Program) (s : EvalState) (x : Val)
    (s1 : EvalState), runM (evalPrim ap op xs) q s = .ok (x, s1) →
    s1 = s ∧ PrimV q.layouts op xs x ∧ ((∀ y ∈ xs, DD y) → DD x)

mutual
/-- Code with no call, no closure and no `apply`, whose primitives are in `W` (a two-operand
`&&` / `||` is evaluated without its primitive, lazily). -/
def cleanE (W : Prim → Bool) : Expr → Bool
  | .var _ => true
  | .lit _ => true
  | .prim op as =>
    (W op || ((op == .bool_and || op == .bool_or) && as.length == 2)) && cleanEs W as
  | .field e _ => cleanE W e
  | .construct _ _ as => cleanFs W as
  | _ => false

def cleanEs (W : Prim → Bool) : List Expr → Bool
  | [] => true
  | e :: es => cleanE W e && cleanEs W es

def cleanFs (W : Prim → Bool) : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: es => cleanE W e && cleanFs W es

def cleanS (W : Prim → Bool) : Stmt → Bool
  | .let_ _ _ e | .var_ _ _ e | .return_ e => cleanE W e
  | .declare _ _ | .continue_ | .unreachable_ => true
  | .assign ts => cleanFs W ts
  | .if_ c t e => cleanE W c && cleanB W t && cleanB W e
  | .match_ s _ arms d => cleanE W s && cleanArms W arms &&
      (match d with | some b => cleanB W b | none => true)
  | .loop b => cleanB W b

def cleanB (W : Prim → Bool) : List Stmt → Bool
  | [] => true
  | s :: rest => cleanS W s && cleanB W rest

def cleanArms (W : Prim → Bool) : List Arm → Bool
  | [] => true
  | .mk _ _ b :: arms => cleanB W b && cleanArms W arms
end

/-! ## Names (`ren_sim`, in `UnrecurseRename.lean`) -/

mutual
/-- The names a block binds (`let`, `var`, `declare`, the locals of `match` arms), not
looking into closures. -/
def bindersB : List Stmt → List String
  | [] => []
  | s :: rest => bindersS s ++ bindersB rest

def bindersS : Stmt → List String
  | .let_ n _ _ | .var_ n _ _ | .declare n _ => [n]
  | .if_ _ t e => bindersB t ++ bindersB e
  | .match_ _ _ arms d => bindersArms arms ++ (match d with | some b => bindersB b | none => [])
  | .loop b => bindersB b
  | _ => []

def bindersArms : List Arm → List String
  | [] => []
  | .mk _ bs b :: arms => bs.map (·.2) ++ bindersB b ++ bindersArms arms
end

mutual
/-- The names an expression reads (closures included). -/
def refsE : Expr → List String
  | .var n => [n]
  | .lit _ => []
  | .call _ as | .prim _ as => refsEs as
  | .apply f as => refsE f ++ refsEs as
  | .field e _ => refsE e
  | .construct _ _ as => refsFs as
  | .lambda _ _ b => refsB b

def refsEs : List Expr → List String
  | [] => []
  | e :: es => refsE e ++ refsEs es

def refsFs : List (String × Expr) → List String
  | [] => []
  | (_, e) :: es => refsE e ++ refsFs es

/-- The names a block reads or assigns. -/
def refsB : List Stmt → List String
  | [] => []
  | s :: rest => refsS s ++ refsB rest

def refsS : Stmt → List String
  | .let_ _ _ e | .var_ _ _ e | .return_ e => refsE e
  | .assign ts => ts.map (·.1) ++ refsFs ts
  | .if_ c t e => refsE c ++ refsB t ++ refsB e
  | .match_ s _ arms d => refsE s ++ refsArms arms ++ (match d with | some b => refsB b | none => [])
  | .loop b => refsB b
  | _ => []

def refsArms : List Arm → List String
  | [] => []
  | .mk _ _ b :: arms => refsB b ++ refsArms arms
end

/-- The keys of an environment. -/
def keys (E : Env) : List String := E.map (·.1)

/-- `U` agrees with `E` on the names of `S`, renamed by `r`. -/
def LkRel (r : String → String) (S : String → Bool) (E U : Env) : Prop :=
  ∀ x, S x = true → U.lookup (r x) = E.lookup x

/-- A name `U` binds that is not the image of a name of `S` keeps its value. -/
def Junk (r : String → String) (S : String → Bool) (U U1 : Env) : Prop :=
  ∀ k, (∀ x, S x = true → r x ≠ k) → U1.lookup k = U.lookup k

/-- How the flows of a block and of its renaming correspond. -/
def FlRel (r : String → String) (S : String → Bool) (U : Env) : Flow → Flow → Prop
  | .ret v, .ret w => v = w
  | .next E1, .next U1 => LkRel r S E1 U1 ∧ (keys E1).Nodup ∧ (keys U1).Nodup ∧ Junk r S U U1
  | .cont E1, .cont U1 => LkRel r S E1 U1 ∧ (keys E1).Nodup ∧ (keys U1).Nodup ∧ Junk r S U U1
  | _, _ => False

end Correctness.Passes.UR
