import Leanto.IR
import Leanto.IR.Value
import Leanto.IR.EvalPrim

/-!
# Evaluating the Core IR

`proposals/ir-eval.md`: the semantics of `Expr` and `Stmt`, and of calls.

**Environments.** A local environment is a list of bindings, the innermost
first. `let`, `var` and `declare` prepend a binding; `assign` replaces the
first binding of its name in place, so its length never changes. A block
starts with the length its enclosing scope had, and when it ends the bindings
it prepended are dropped (`scopedBlockD`). So a name bound inside an `if` or an
arm cannot be read after it, while an `assign` of an outer name (a join point
or a loop variable) is seen by the code after it.

**Flow.** A block ends by falling off its end (`next`), by `return_` (`ret`),
or by `continue_` (`cont`), which goes to the start of the innermost `loop`.
A `loop` whose body falls off its end repeats, as `while (true)` does.

**Short-circuit.** `bool_and` and `bool_or` on two operands are evaluated
lazily, as Lean's `and` and `or` are: the second operand runs only when the
first does not decide the result. The rest of the primitives are strict.

**Calls.** A call spends one unit of fuel, and so does a `let`, a `var`, a
`declare`, an `assign`, an `if`, a `match` and a loop iteration, so a
non-terminating evaluation fails with `fuel exhausted` rather than hanging.
-/

namespace Leanto.IR.Eval

open Leanto.IR
open Lean (Name)

/-- The bindings in scope, the innermost first. -/
abbrev Env := List (String × Val)

/-- How a block ends. -/
inductive Flow where
  | next (env : Env)
  | ret (v : Val)
  | cont (env : Env)

/-- A value bound at IR type `ty`, numerals of a fixed width taking that width.
A list and an array have one representation
in every backend, and a primitive on one may be applied to the other (see
`EvalPrim`, "Sequences"), so the declared type of a binding says which kind the
value is. Shallow: only the outer sequence is converted. -/
def coerce : Ty → Val → Val
  | .list _, .array xs => .list xs.toList
  | .array _, .list xs => .array xs.toArray
  | .uint b, .nat n => .uint b (n % 2 ^ b)
  | .sint b, .nat n => .sint b ((sops b).map (·.ofInt (Int.ofNat n)) |>.getD 0)
  | .sint b, .int i => .sint b ((sops b).map (·.ofInt i) |>.getD 0)
  | _, v => v

/-- The value of a literal. -/
def litVal : Lit → Val
  | .nat n => .nat n
  | .str s => .str s
  | .char c => .char c
  | .bool b => .bool b
  | .unit => .unit
  | .sint bits n => .sint bits n
  | .float bits => .float (Float.ofBits bits)

/-- The value of a variable in `env`. -/
def lookupVar (env : Env) (n : String) : EvalM Val :=
  match env.lookup n with
  | some .undef => failWith s!"variable {n} is read before it is assigned"
  | some v => pure v
  | none => failWith s!"unbound variable {n}"

/-- `env` with the first binding of `n` replaced by `v` (its length is unchanged). -/
def assignVar (env : Env) (n : String) (v : Val) : EvalM Env := do
  if !env.any (·.1 == n) then failWith s!"assignment to an unbound variable {n}"
  let rec go : Env → Env
    | [] => []
    | (k, w) :: rest => if k == n then (k, v) :: rest else (k, w) :: go rest
  return go env

/-- The field `f` of a value (a structure, a pair, or `Nat53`/`Int53`'s `val`). -/
def fieldOf (v : Val) (f : String) : EvalM Val :=
  match v, f with
  | .rec_ _ _ fs, _ =>
    match fs.lookup f with
    | some w => pure w
    | none => failWith s!"no field {f} in {v.describe}"
  | .prod a _, "fst" => pure a
  | .prod _ b, "snd" => pure b
  | .nat n, "val" => pure (.nat n)
  | .int i, "val" => pure (.int i)
  | _, _ => failWith s!"field {f} of {v.describe}"

/-- The constructor a value is, and its fields by name, as a `match` sees it:
the builtin types as their Lean constructors (`Option`: `none`/`some`;
`List`: `nil`/`cons`; `Except`: `error`/`ok`; `Prod`: `mk`). -/
def ctorOf : Val → EvalM (String × List (String × Val))
  | .opt none => pure ("none", [])
  | .opt (some a) => pure ("some", [("val", a)])
  | .list [] => pure ("nil", [])
  | .list (h :: t) => pure ("cons", [("head", h), ("tail", .list t)])
  | .exc (.error e) => pure ("error", [("error", e)])
  | .exc (.ok a) => pure ("ok", [("ok", a)])
  | .prod a b => pure ("mk", [("fst", a), ("snd", b)])
  | .bool true => pure ("true", [])
  | .bool false => pure ("false", [])
  | .rec_ _ c fs => pure (c, fs)
  | v => refuse s!"match on {v.describe}" "no constructor names for this value"

/-- The message of a depth index that runs out. Unreachable from a run whose
state fuel did not run out first (see `depthBound`), and worded as `tick`'s. -/
def depthExhausted {α : Type} : EvalM α :=
  failWith "fuel exhausted (a non-terminating evaluation, or a budget too small)"

/-!
Every evaluation function takes a *depth index* `d : Nat` first and recurses
structurally on it: each recursive call (into a subexpression, a statement,
a block, a call, a closure or a loop iteration) passes `d`, the predecessor of
the index it was given. So the mutual block is total with no `partial`, and
the result of a call is exactly the result of the original `partial`
definitions, with the same heap threading and the same `tick` accounting in
`EvalState.fuel`. The index is a separate, larger budget than the fuel: see
`depthBound`.
-/

mutual

/-- The value of an expression. -/
def evalExprD : Nat → Env → Expr → EvalM Val
  | 0, _, _ => depthExhausted
  | d + 1, env, e =>
    match e with
    | .var n => lookupVar env n
    | .lit l => pure (litVal l)
    | .call f args => do
      let vs ← args.mapM (evalExprD d env)
      let p ← read
      match p.fns[f]? with
      | some dec => callFnD d dec vs
      | none => refuse s!"call of {f.toString}" "no function of that name in the program"
    | .prim .bool_and [a, b] => do
      -- Lean's `and` and `or` are lazy in their second argument (`x && y`
      -- is `match x with | true => y | false => false`), and the backends
      -- emit the short-circuit operators: `b` runs only when `a` asks for it.
      if (← boolOf (← evalExprD d env a)) then
        pure (.bool (← boolOf (← evalExprD d env b)))
      else pure (.bool false)
    | .prim .bool_or [a, b] => do
      if (← boolOf (← evalExprD d env a)) then pure (.bool true)
      else pure (.bool (← boolOf (← evalExprD d env b)))
    | .prim op args => do
      let vs ← args.mapM (evalExprD d env)
      evalPrim (applyValD d) op vs
    | .apply f args => do
      let fv ← evalExprD d env f
      let vs ← args.mapM (evalExprD d env)
      applyValD d fv vs
    | .field e f => do fieldOf (← evalExprD d env e) f
    | .construct ty c args => do
      let fs ← args.mapM fun (n, e) => do pure (n, ← evalExprD d env e)
      pure (.rec_ ty c fs)
    | .lambda ps ret body => pure (.fn ps ret body env)

/-- A call of a function of the program. -/
def callFnD : Nat → FnDecl → List Val → EvalM Val
  | 0, _, _ => depthExhausted
  | d + 1, dec, args => do
    tick
    if dec.params.length != args.length then
      failWith s!"{dec.name} takes {dec.params.length} arguments, given {args.length}"
    try
      let env := (dec.params.zip args).map fun ((n, t), v) => (n, coerce t v)
      runBodyD d env dec.ret dec.body
    catch e =>
      throw { e with path := e.path ++ [dec.name.toString] }

/-- Apply a closure value to arguments. -/
def applyValD : Nat → Val → List Val → EvalM Val
  | 0, _, _ => depthExhausted
  | d + 1, fv, args =>
    match fv with
    | .fn ps ret body env => do
      tick
      if ps.length != args.length then
        failWith s!"a closure takes {ps.length} arguments, given {args.length}"
      let bound := (ps.zip args).map fun ((n, t), v) => (n, coerce t v)
      runBodyD d (env ++ bound) ret body
    | v => failWith s!"apply of {v.describe}"

/-- The value a body returns. -/
def runBodyD : Nat → Env → Ty → List Stmt → EvalM Val
  | 0, _, _, _ => depthExhausted
  | d + 1, env, ret, body => do
    match ← execBlockD d env body with
    | .ret v => pure (coerce ret v)
    | .next _ => failWith "a body ended without returning"
    | .cont _ => failWith "continue outside a loop"

/-- Run a block whose bindings are local to it: the bindings it prepended
are dropped when it ends (`outer` is the scope it starts in). -/
def scopedBlockD : Nat → Env → Env → List Stmt → EvalM Flow
  | 0, _, _, _ => depthExhausted
  | d + 1, outer, inner, b => do
    let fl ← execBlockD d inner b
    let trim (e : Env) := e.drop (e.length - outer.length)
    match fl with
    | .next e => pure (.next (trim e))
    | .cont e => pure (.cont (trim e))
    | .ret v => pure (.ret v)

/-- Run statements in order, stopping at the first that returns or continues. -/
def execBlockD : Nat → Env → List Stmt → EvalM Flow
  | _, env, [] => pure (.next env)
  | 0, _, _ :: _ => depthExhausted
  | d + 1, env, s :: rest => do
    match ← execStmtD d env s with
    | .next env' => execBlockD d env' rest
    | fl => pure fl

def execStmtD : Nat → Env → Stmt → EvalM Flow
  | 0, _, _ => depthExhausted
  | d + 1, env, st =>
    match st with
    | .let_ n ty e => do
      tick
      pure (.next ((n, coerce ty (← evalExprD d env e)) :: env))
    | .declare n _ => do
      tick
      pure (.next ((n, .undef) :: env))
    | .var_ n ty e => do
      tick
      pure (.next ((n, coerce ty (← evalExprD d env e)) :: env))
    | .assign ts => do
      tick
      -- every right side is evaluated before any target is bound
      let vs ← ts.mapM fun (n, e) => do pure (n, ← evalExprD d env e)
      let env' ← vs.foldlM (fun env (n, v) => assignVar env n v) env
      pure (.next env')
    | .match_ scrut _ arms dflt => do
      tick
      let (c, fs) ← ctorOf (← evalExprD d env scrut)
      match arms.find? (fun | .mk ctor _ _ => ctor == c) with
      | some (.mk _ binds body) =>
        let env' ← binds.foldlM (init := env) fun env (f, l) =>
          match fs.lookup f with
          | some v => pure ((l, v) :: env)
          | none => failWith s!"a match on {c} binds {f}, which it does not have"
        scopedBlockD d env env' body
      | none =>
        match dflt with
        | some b => scopedBlockD d env env b
        | none => failWith s!"no arm of the match matches {c}"
    | .if_ c t e => do
      tick
      match ← evalExprD d env c with
      | .bool true => scopedBlockD d env env t
      | .bool false => scopedBlockD d env env e
      | v => failWith s!"an if on {v.describe}"
    | .loop body => runLoopD d env body
    | .continue_ => pure (.cont env)
    | .return_ e => do pure (.ret (← evalExprD d env e))
    | .unreachable_ => failWith "an unreachable branch was reached"

/-- A loop: each iteration starts from the environment the last one left
(its own bindings dropped), until a `return_`. -/
def runLoopD : Nat → Env → List Stmt → EvalM Flow
  | 0, _, _ => depthExhausted
  | d + 1, outer, body => do
    tick
    match ← scopedBlockD d outer outer body with
    | .ret v => pure (.ret v)
    | .next e | .cont e => runLoopD d e body

end

mutual
/-- The number of nodes of an expression (a computable size, so a bound on the
syntactic depth of a body: see `depthBound`). -/
def exprNodes : Expr → Nat
  | .var _ | .lit _ => 1
  | .call _ as | .prim _ as => 1 + exprsNodes as
  | .apply f as => 1 + exprNodes f + exprsNodes as
  | .field e _ => 1 + exprNodes e
  | .construct _ _ as => 1 + fieldsNodes as
  | .lambda _ _ b => 1 + stmtsNodes b

def exprsNodes : List Expr → Nat
  | [] => 0
  | e :: es => exprNodes e + exprsNodes es

def fieldsNodes : List (String × Expr) → Nat
  | [] => 0
  | (_, e) :: es => exprNodes e + fieldsNodes es

def stmtNodes : Stmt → Nat
  | .let_ _ _ e | .var_ _ _ e | .return_ e => 1 + exprNodes e
  | .declare .. | .continue_ | .unreachable_ => 1
  | .assign ts => 1 + fieldsNodes ts
  | .match_ s _ arms d => 1 + exprNodes s + armsNodes arms + (match d with | some b => stmtsNodes b | none => 0)
  | .if_ c t e => 1 + exprNodes c + stmtsNodes t + stmtsNodes e
  | .loop b => 1 + stmtsNodes b

def stmtsNodes : List Stmt → Nat
  | [] => 0
  | st :: ss => stmtNodes st + stmtsNodes ss

def armsNodes : List Arm → Nat
  | [] => 0
  | .mk _ _ b :: as => stmtsNodes b + armsNodes as
end

/-- The program a list of modules defines. -/
def Program.ofModules (mods : Array Module) : Program :=
  { fns := mods.foldl (init := {}) fun acc m =>
      m.fns.foldl (init := acc) fun acc f => acc.insert f.name f
    nodes := mods.foldl (init := 0) fun acc m =>
      m.fns.foldl (init := acc) fun acc f => acc + f.params.length + stmtsNodes f.body
    layouts := mods.foldl (init := {}) fun acc m =>
      m.types.foldl (init := acc) fun acc t => match t with
        | .struct n _ fs => acc.insert (layoutKey n "*") (0, fs.map (·.name))
        | .enum n cs _ => (cs.zipIdx).foldl (fun acc (c, i) => acc.insert (layoutKey n c) (i, [])) acc
        | .union n _ cs => (cs.zipIdx).foldl (fun acc (c, i) => acc.insert (layoutKey n c.name) (i, c.fields.map (·.name))) acc }

/-- The depth index a run of `fuel` units is given. Every recursive call of the
evaluator is either a unit of fuel (`tick`) or a step down a syntax tree
(an expression, a statement, a list of statements) before the next tick. So
the call depth at any point is at most `fuel + 1` times the syntactic depth of
the program plus a constant, and the syntactic depth is at most the program's
size: `(fuel + 1) * (size + 8)` is never reached before the fuel runs out, which
is therefore the only fault a run can end in for lack of budget. -/
def depthBound (p : Program) (fuel : Nat) : Nat :=
  (fuel + 1) * (p.nodes + 8)

/-- A call of a function of the program, with the depth index of the run
(`depthBound`). -/
def callFn (d : FnDecl) (args : List Val) : EvalM Val := do
  callFnD (depthBound (← read) (← get).fuel) d args

/-- Apply a closure value to arguments, with the depth index of the run. -/
def applyVal (fv : Val) (args : List Val) : EvalM Val := do
  applyValD (depthBound (← read) (← get).fuel) fv args

/-- Evaluate the call `f args` of `p`, with at most `fuel` units of work.
`none` for a function the program does not define. -/
def evalCall (p : Program) (f : Name) (args : List Val) (fuel : Nat := 100000000) :
    Except Fault Val :=
  match p.fns[f]? with
  | none => Except.error { kind := .refused, msg := s!"{f.toString}: no function of that name in the program" }
  | some d =>
    match ((callFnD (depthBound p fuel) d args).run p).run { fuel } with
    | Except.ok (v, _) => Except.ok v
    | Except.error e => Except.error e

end Leanto.IR.Eval
