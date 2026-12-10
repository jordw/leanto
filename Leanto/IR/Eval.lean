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
it prepended are dropped (`scopedBlock`). So a name bound inside an `if` or an
arm cannot be read after it, while an `assign` of an outer name (a join point
or a loop variable) is seen by the code after it.

**Flow.** A block ends by falling off its end (`next`), by `return_` (`ret`),
or by `continue_` (`cont`), which goes to the start of the innermost `loop`.
A `loop` whose body falls off its end repeats, as `while (true)` does.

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

mutual

/-- The value of an expression. -/
partial def evalExpr (env : Env) : Expr → EvalM Val
  | .var n => lookupVar env n
  | .lit l => pure (litVal l)
  | .call f args => do
    let vs ← args.mapM (evalExpr env)
    let p ← read
    match p.fns[f]? with
    | some d => callFn d vs
    | none => refuse s!"call of {f.toString}" "no function of that name in the program"
  | .prim op args => do
    let vs ← args.mapM (evalExpr env)
    evalPrim applyVal op vs
  | .apply f args => do
    let fv ← evalExpr env f
    let vs ← args.mapM (evalExpr env)
    applyVal fv vs
  | .field e f => do fieldOf (← evalExpr env e) f
  | .construct ty c args => do
    let fs ← args.mapM fun (n, e) => do pure (n, ← evalExpr env e)
    pure (.rec_ ty c fs)
  | .lambda ps ret body => pure (.fn ps ret body env)

/-- A call of a function of the program. -/
partial def callFn (d : FnDecl) (args : List Val) : EvalM Val := do
  tick
  if d.params.length != args.length then
    failWith s!"{d.name} takes {d.params.length} arguments, given {args.length}"
  try
    let env := (d.params.zip args).map fun ((n, t), v) => (n, coerce t v)
    runBody env d.ret d.body
  catch e =>
    throw { e with path := e.path ++ [d.name.toString] }

/-- Apply a closure value to arguments. -/
partial def applyVal (fv : Val) (args : List Val) : EvalM Val := do
  match fv with
  | .fn ps ret body env =>
    tick
    if ps.length != args.length then
      failWith s!"a closure takes {ps.length} arguments, given {args.length}"
    let bound := (ps.zip args).map fun ((n, t), v) => (n, coerce t v)
    runBody (env ++ bound) ret body
  | v => failWith s!"apply of {v.describe}"

/-- The value a body returns. -/
partial def runBody (env : Env) (ret : Ty) (body : List Stmt) : EvalM Val := do
  match ← execBlock env body with
  | .ret v => pure (coerce ret v)
  | .next _ => failWith "a body ended without returning"
  | .cont _ => failWith "continue outside a loop"

/-- Run a block whose bindings are local to it: the bindings it prepended
are dropped when it ends (`outer` is the scope it starts in). -/
partial def scopedBlock (outer inner : Env) (b : List Stmt) : EvalM Flow := do
  let fl ← execBlock inner b
  let trim (e : Env) := e.drop (e.length - outer.length)
  match fl with
  | .next e => pure (.next (trim e))
  | .cont e => pure (.cont (trim e))
  | .ret v => pure (.ret v)

/-- Run statements in order, stopping at the first that returns or continues. -/
partial def execBlock (env : Env) : List Stmt → EvalM Flow
  | [] => pure (.next env)
  | s :: rest => do
    match ← execStmt env s with
    | .next env' => execBlock env' rest
    | fl => pure fl

partial def execStmt (env : Env) : Stmt → EvalM Flow
  | .let_ n ty e => do
    tick
    pure (.next ((n, coerce ty (← evalExpr env e)) :: env))
  | .declare n _ => do
    tick
    pure (.next ((n, .undef) :: env))
  | .var_ n ty e => do
    tick
    pure (.next ((n, coerce ty (← evalExpr env e)) :: env))
  | .assign ts => do
    tick
    -- every right side is evaluated before any target is bound
    let vs ← ts.mapM fun (n, e) => do pure (n, ← evalExpr env e)
    let env' ← vs.foldlM (fun env (n, v) => assignVar env n v) env
    pure (.next env')
  | .match_ scrut _ arms dflt => do
    tick
    let (c, fs) ← ctorOf (← evalExpr env scrut)
    match arms.find? (fun | .mk ctor _ _ => ctor == c) with
    | some (.mk _ binds body) =>
      let env' ← binds.foldlM (init := env) fun env (f, l) =>
        match fs.lookup f with
        | some v => pure ((l, v) :: env)
        | none => failWith s!"a match on {c} binds {f}, which it does not have"
      scopedBlock env env' body
    | none =>
      match dflt with
      | some b => scopedBlock env env b
      | none => failWith s!"no arm of the match matches {c}"
  | .if_ c t e => do
    tick
    match ← evalExpr env c with
    | .bool true => scopedBlock env env t
    | .bool false => scopedBlock env env e
    | v => failWith s!"an if on {v.describe}"
  | .loop body => runLoop env body
  | .continue_ => pure (.cont env)
  | .return_ e => do pure (.ret (← evalExpr env e))
  | .unreachable_ => failWith "an unreachable branch was reached"

/-- A loop: each iteration starts from the environment the last one left
(its own bindings dropped), until a `return_`. -/
partial def runLoop (outer : Env) (body : List Stmt) : EvalM Flow := do
  tick
  match ← scopedBlock outer outer body with
  | .ret v => pure (.ret v)
  | .next e | .cont e => runLoop e body

end

/-- The program a list of modules defines. -/
def Program.ofModules (mods : Array Module) : Program :=
  { fns := mods.foldl (init := {}) fun acc m =>
      m.fns.foldl (init := acc) fun acc f => acc.insert f.name f
    layouts := mods.foldl (init := {}) fun acc m =>
      m.types.foldl (init := acc) fun acc t => match t with
        | .struct n _ fs => acc.insert (layoutKey n "*") (0, fs.map (·.name))
        | .enum n cs _ => (cs.zipIdx).foldl (fun acc (c, i) => acc.insert (layoutKey n c) (i, [])) acc
        | .union n _ cs => (cs.zipIdx).foldl (fun acc (c, i) => acc.insert (layoutKey n c.name) (i, c.fields.map (·.name))) acc }

/-- Evaluate the call `f args` of `p`, with at most `fuel` units of work.
`none` for a function the program does not define. -/
def evalCall (p : Program) (f : Name) (args : List Val) (fuel : Nat := 100000000) :
    Except Fault Val :=
  match p.fns[f]? with
  | none => Except.error { kind := .refused, msg := s!"{f.toString}: no function of that name in the program" }
  | some d =>
    match ((callFn d args).run p).run { fuel } with
    | Except.ok (v, _) => Except.ok v
    | Except.error e => Except.error e

end Leanto.IR.Eval
