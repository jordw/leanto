import Leanto.IR.Eval
import Correctness.Target.Rust.ToIR

/-!
# A value semantics for the Rust AST (`Leanto/Backend/RustAst.lean`)

The model, stated once:

* **Values are immutable.** `e.clone()`, `&e` and `*e` denote the value `e`
  denotes; a move does too. rustc's borrow checker is trusted to reject a move
  of a value that is used again: a wrong move is a compile error, never a wrong
  value, so the semantics does not model ownership at all.
* **An in-place update is a functional update.** Rust's runtime updates a
  list or a map in place only when it holds the sole reference (`Arc`'s count),
  and an update of a shared one copies, so a method such as `push` (which takes
  `self` by value) denotes the Lean primitive `array_push` whichever it does.
  What the runtime functions compute is not modelled here: a call of one is
  the IR primitive it is tagged with (`RExpr.prim op`), evaluated by the IR's
  own `evalPrim`; its spelling (`Form`) has no meaning. That correspondence is
  the trusted table of the Rust backend, tested by running the conformance
  vectors through this evaluator and through the compiled crate
  (`tests/rs-ast`), and proved for the arithmetic core in `Correctness/Runtime`.
* **Control flow, scoping, binding and calls are Rust's** and are written out
  here as the Rust evaluator, one function per construct, with the same fuel
  and depth accounting as `Leanto/IR/Eval.lean` so that the two compare
  exactly (`Correctness/Target/Rust/Check.lean`).

A user function is run from its tree when it has one (`RP`), else as the IR
declaration: the functions leanto prints by its older path stay exactly the IR,
so a program is a mix of proved and unproved functions, and the theorem holds
for the mix.
-/

namespace Correctness.Target.Rust

open Leanto.IR Leanto.IR.Eval Leanto.Backend.Rust.Ast
open Lean (Name)

/-- The functions that have a tree. -/
abbrev RP := Name → Option RFn

/-- Whether an arm is for constructor `k`. -/
def _root_.Leanto.Backend.Rust.Ast.RArm.isCtor (k : String) : RArm → Bool
  | .mk c .. => c == k

/-- A tree without its outermost decorations. -/
def stripR : RExpr → RExpr
  | .clone e | .borrow e | .deref e | .parenDeref e | .recCall _ e => stripR e
  | e => e

mutual

def evalRE (rp : RP) : Nat → Env → RExpr → EvalM Val
  | 0, _, _ => depthExhausted
  | d + 1, env, e =>
    match stripR e with
    | .var x _ => lookupVar env x
    | .lit l _ _ => pure (litVal l)
    | .call f _ args => do
      let vs ← args.mapM (evalRE rp d env)
      match rp f with
      | some rf => callR rp d rf vs
      | none =>
        let p ← read
        match p.fns[f]? with
        | some dec => callFnD d dec vs
        | none => refuse s!"call of {f.toString}" "no function of that name in the program"
    | .prim .bool_and form [a, b] => do
      -- Rust's `&&` and `||` are lazy, as the IR evaluator's are.
      if (← boolOf (← evalRE rp d env a)) then
        pure (.bool (← boolOf (← evalRE rp d env b)))
      else pure (.bool false)
    | .prim .bool_or form [a, b] => do
      if (← boolOf (← evalRE rp d env a)) then pure (.bool true)
      else pure (.bool (← boolOf (← evalRE rp d env b)))
    | .prim op _ args => do
      let vs ← args.mapM (evalRE rp d env)
      evalPrim (applyValD d) op vs
    | .field e f _ => do fieldOf (← evalRE rp d env e) f
    -- a closure runs as the IR it was checked against (`chkE_toIR`): its tree body erased
    | .lam ps ret body _ => pure (.fn ps ret (toIRB body) env)
    | .apply f _ args => do
      let fv ← evalRE rp d env f
      let vs ← args.mapM (evalRE rp d env)
      applyValD d fv vs
    | .construct ty c _ _ fs => do
      let vs ← fs.mapM fun (.mk f _ _ e) => do pure (f, ← evalRE rp d env e)
      pure (.rec_ ty c vs)
    | _ => failWith "a decoration is not an expression"

def callR (rp : RP) : Nat → RFn → List Val → EvalM Val
  | 0, _, _ => depthExhausted
  | d + 1, rf, args => do
    tick
    if rf.params.length != args.length then
      failWith s!"{rf.name} takes {rf.params.length} arguments, given {args.length}"
    try
      let env := (rf.params.zip args).map fun ((n, t), v) => (n, coerce t v)
      runBodyR rp d env rf.ret rf.body
    catch e =>
      throw { e with path := e.path ++ [rf.name.toString] }

def runBodyR (rp : RP) : Nat → Env → Ty → List RStmt → EvalM Val
  | 0, _, _, _ => depthExhausted
  | d + 1, env, ret, body => do
    match ← execBlockR rp d env body with
    | .ret v => pure (coerce ret v)
    | .next _ => failWith "a body ended without returning"
    | .cont _ => failWith "continue outside a loop"

def scopedBlockR (rp : RP) : Nat → Env → Env → List RStmt → EvalM Flow
  | 0, _, _, _ => depthExhausted
  | d + 1, outer, inner, b => do
    let fl ← execBlockR rp d inner b
    let trim (e : Env) := e.drop (e.length - outer.length)
    match fl with
    | .next e => pure (.next (trim e))
    | .cont e => pure (.cont (trim e))
    | .ret v => pure (.ret v)

def execBlockR (rp : RP) : Nat → Env → List RStmt → EvalM Flow
  | _, env, [] => pure (.next env)
  | 0, _, _ :: _ => depthExhausted
  | d + 1, env, s :: rest => do
    match ← execStmtR rp d env s with
    | .next env' => execBlockR rp d env' rest
    | fl => pure fl

def execStmtR (rp : RP) : Nat → Env → RStmt → EvalM Flow
  | 0, _, _ => depthExhausted
  | d + 1, env, st =>
    match st with
    | .let_ x _ ty _ _ e => do
      tick
      pure (.next ((x, coerce ty (← evalRE rp d env e)) :: env))
    | .declare x .. => do
      tick
      pure (.next ((x, .undef) :: env))
    | .assign ts | .assignVal ts | .assignJoin _ ts => do
      tick
      let vs ← ts.mapM fun t => do pure (t.x, ← evalRE rp d env t.e)
      let env' ← vs.foldlM (fun env (n, v) => assignVar env n v) env
      pure (.next env')
    | .addAssign x _ k => do
      -- `x += k` is `x = index_add x k`
      tick
      let vs ← [(x, k)].mapM fun (n, k) => do pure (n, ← evalAddR rp d env n k)
      let env' ← vs.foldlM (fun env (n, v) => assignVar env n v) env
      pure (.next env')
    | .if_ _ c t e => do
      tick
      match ← evalRE rp d env c with
      | .bool true => scopedBlockR rp d env env t
      | .bool false => scopedBlockR rp d env env e
      | v => failWith s!"an if on {v.describe}"
    | .match_ _ scrut _ arms dflt => do
      tick
      let (c, fs) ← ctorOf (← evalRE rp d env scrut)
      match arms.find? (RArm.isCtor c) with
      | some (.mk _ binds _ _ body) =>
        let env' ← binds.foldlM (init := env) fun env (f, l) =>
          match fs.lookup f with
          | some v => pure ((l, v) :: env)
          | none => failWith s!"a match on {c} binds {f}, which it does not have"
        scopedBlockR rp d env env' body
      | none =>
        match dflt with
        | some b => scopedBlockR rp d env env b
        | none => failWith s!"no arm of the match matches {c}"
    | .loop body => runLoopR rp d env body
    | .continue_ => pure (.cont env)
    | .ret _ e => do pure (.ret (← evalRE rp d env e))
    | .unreachable _ => failWith "an unreachable branch was reached"

/-- The value of `n + k` for an index `n`, as the IR's primitive node. -/
def evalAddR (rp : RP) : Nat → Env → String → RExpr → EvalM Val
  | 0, _, _, _ => depthExhausted
  | d + 1, env, n, k => do
    let vs ← [RExpr.var n n, k].mapM (evalRE rp d env)
    evalPrim (applyValD d) .index_add vs

def runLoopR (rp : RP) : Nat → Env → List RStmt → EvalM Flow
  | 0, _, _ => depthExhausted
  | d + 1, outer, body => do
    tick
    match ← scopedBlockR rp d outer outer body with
    | .ret v => pure (.ret v)
    | .next e | .cont e => runLoopR rp d e body

end

/-- Call the function `rf` of the Rust program with `fuel` units, as `Eval.evalCall` does. -/
def evalCallR (p : Program) (rp : RP) (rf : RFn) (args : List Val) (fuel : Nat := 100000000) :
    Except Fault Val :=
  match ((callR rp (depthBound p fuel) rf args).run p).run { fuel } with
  | Except.ok (v, _) => Except.ok v
  | Except.error e => Except.error e

end Correctness.Target.Rust
