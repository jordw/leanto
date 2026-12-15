import Leanto.IR.Eval
import Correctness.Target.Go.ToIR

/-!
# A value semantics for the Go AST (`Leanto/Backend/GoAst.lean`)

The model, stated once:

* **Values are the IR's.** Generated Go mirrors the IR's values
  (docs/end-to-end-go.md): a slice is the list of its elements, `rt.Option`,
  `rt.Except`, `rt.Pair`, a struct, a constructor's struct are the IR's option,
  except, pair and record, and `rt.Nat`/`rt.Int` denote their value under the
  representation invariant Correctness/Runtime/Go.lean proves the runtime
  keeps. Go never mutates a value generated code shares: a slice is written in
  place only by the runtime's `...Owned` functions on a slice nothing else holds
  (Leanto/Own.lean), so an update denotes the IR's functional update.
* **A primitive is its tag.** A call of a runtime function, method or operator
  is the IR primitive it is tagged with (`GExpr.prim op`), evaluated by the
  IR's own `evalPrim`; its spelling (`GoE`) has no meaning here. That
  correspondence is the trusted table of the Go backend, tested by running the
  conformance vectors through this evaluator (`leanto-ir-eval --go-ast`) and
  through the compiled Go (lane `go`), and proved per primitive against the
  runtime's code (link 4, Correctness/EndToEnd/GoPrims.lean).
* **A function literal is the IR closure of its body.** Go's function literals
  share the variables they capture (Go spec, "Function literals"); the IR's
  closures copy them. The end-to-end check (`capturesOk`) accepts only functions
  in which no captured variable is assigned, where the two agree.
* **Control flow, scoping, binding and calls are Go's**: `:=` binds, `=`
  assigns, an `if`/`switch` branch is a block whose declarations end with it,
  `for { }` repeats until a `return`, `continue` starts the next iteration,
  `&&` and `||` are lazy (Go spec, "Logical operators"). They are written out
  here as the Go evaluator, one function per construct, with the same fuel and
  depth accounting as `Leanto/IR/Eval.lean` so that the two compare exactly
  (`Correctness/Target/Go/Check.lean`).

The layout the printer chooses (an early-return `if`, a negated condition, a
`match` as an `if` or a `switch`, the arm's `pre` statements) is spelling: the
semantics is of the tree node, and the printer's text is checked to be the
tree's by tests/go-ast.
-/

namespace Correctness.Target.Go

open Leanto.IR Leanto.IR.Eval Leanto.Backend.Go Leanto.Backend.Go.Ast
open Lean (Name)

/-- The functions that have a tree. -/
abbrev GP := Name → Option GFn

/-- Whether an arm is for constructor `k`. -/
def _root_.Leanto.Backend.Go.Ast.GArm.isCtor (k : String) : GArm → Bool
  | .mk c .. => c == k

mutual

def evalGE (gp : GP) : Nat → Env → GExpr → EvalM Val
  | 0, _, _ => depthExhausted
  | d + 1, env, e =>
    match e with
    | .var x _ => lookupVar env x
    | .lit l _ => pure (litVal l)
    | .call f _ args => do
      let vs ← args.mapM (evalGE gp d env)
      match gp f with
      | some gf => callG gp d gf vs
      | none =>
        let p ← read
        match p.fns[f]? with
        | some dec => callFnD d dec vs
        | none => refuse s!"call of {f.toString}" "no function of that name in the program"
    | .prim .bool_and _ [a, b] => do
      -- Go's `&&` and `||` are lazy, as the IR evaluator's are.
      if (← boolOf (← evalGE gp d env a)) then
        pure (.bool (← boolOf (← evalGE gp d env b)))
      else pure (.bool false)
    | .prim .bool_or _ [a, b] => do
      if (← boolOf (← evalGE gp d env a)) then pure (.bool true)
      else pure (.bool (← boolOf (← evalGE gp d env b)))
    | .prim op _ args => do
      let vs ← args.mapM (evalGE gp d env)
      evalPrim (applyValD d) op vs
    | .field e f _ => do fieldOf (← evalGE gp d env e) f
    -- a function literal is the IR closure of its body (`chkE_toIR`)
    | .lam ps ret body _ => pure (.fn ps ret (toIRB body) env)
    | .apply f _ args => do
      let fv ← evalGE gp d env f
      let vs ← args.mapM (evalGE gp d env)
      applyValD d fv vs
    | .construct ty c _ fs => do
      let vs ← fs.mapM fun (.mk f e) => do pure (f, ← evalGE gp d env e)
      pure (.rec_ ty c vs)

def callG (gp : GP) : Nat → GFn → List Val → EvalM Val
  | 0, _, _ => depthExhausted
  | d + 1, gf, args => do
    tick
    if gf.params.length != args.length then
      failWith s!"{gf.name} takes {gf.params.length} arguments, given {args.length}"
    try
      let env := (gf.params.zip args).map fun ((n, t), v) => (n, coerce t v)
      runBodyG gp d env gf.ret gf.body
    catch e =>
      throw { e with path := e.path ++ [gf.name.toString] }

def runBodyG (gp : GP) : Nat → Env → Ty → List GStmt → EvalM Val
  | 0, _, _, _ => depthExhausted
  | d + 1, env, ret, body => do
    match ← execBlockG gp d env body with
    | .ret v => pure (coerce ret v)
    | .next _ => failWith "a body ended without returning"
    | .cont _ => failWith "continue outside a loop"

def scopedBlockG (gp : GP) : Nat → Env → Env → List GStmt → EvalM Flow
  | 0, _, _, _ => depthExhausted
  | d + 1, outer, inner, b => do
    let fl ← execBlockG gp d inner b
    let trim (e : Env) := e.drop (e.length - outer.length)
    match fl with
    | .next e => pure (.next (trim e))
    | .cont e => pure (.cont (trim e))
    | .ret v => pure (.ret v)

def execBlockG (gp : GP) : Nat → Env → List GStmt → EvalM Flow
  | _, env, [] => pure (.next env)
  | 0, _, _ :: _ => depthExhausted
  | d + 1, env, s :: rest => do
    match ← execStmtG gp d env s with
    | .next env' => execBlockG gp d env' rest
    | fl => pure fl

def execStmtG (gp : GP) : Nat → Env → GStmt → EvalM Flow
  | 0, _, _ => depthExhausted
  | d + 1, env, st =>
    match st with
    | .let_ x _ ty _ _ e => do
      tick
      pure (.next ((x, coerce ty (← evalGE gp d env e)) :: env))
    | .declare x .. => do
      tick
      pure (.next ((x, .undef) :: env))
    | .assign ts => do
      tick
      let vs ← ts.mapM fun t => do pure (t.x, ← evalGE gp d env t.e)
      let env' ← vs.foldlM (fun env (n, v) => assignVar env n v) env
      pure (.next env')
    | .if_ c t e _ => do
      tick
      match ← evalGE gp d env c with
      | .bool true => scopedBlockG gp d env env t
      | .bool false => scopedBlockG gp d env env e
      | v => failWith s!"an if on {v.describe}"
    | .match_ scrut _ arms dflt _ _ => do
      tick
      let (c, fs) ← ctorOf (← evalGE gp d env scrut)
      match arms.find? (GArm.isCtor c) with
      | some (.mk _ binds _ _ body) =>
        let env' ← binds.foldlM (init := env) fun env (f, l) =>
          match fs.lookup f with
          | some v => pure ((l, v) :: env)
          | none => failWith s!"a match on {c} binds {f}, which it does not have"
        scopedBlockG gp d env env' body
      | none =>
        match dflt with
        | some b => scopedBlockG gp d env env b
        | none => failWith s!"no arm of the match matches {c}"
    | .loop body => runLoopG gp d env body
    | .continue_ => pure (.cont env)
    | .ret e => do pure (.ret (← evalGE gp d env e))
    | .unreachable _ => failWith "an unreachable branch was reached"

def runLoopG (gp : GP) : Nat → Env → List GStmt → EvalM Flow
  | 0, _, _ => depthExhausted
  | d + 1, outer, body => do
    tick
    match ← scopedBlockG gp d outer outer body with
    | .ret v => pure (.ret v)
    | .next e | .cont e => runLoopG gp d e body

end

/-- Call the function `gf` of the Go program with `fuel` units, as `Eval.evalCall` does. -/
def evalCallG (p : Program) (gp : GP) (gf : GFn) (args : List Val) (fuel : Nat := 100000000) :
    Except Fault Val :=
  match ((callG gp (depthBound p fuel) gf args).run p).run { fuel } with
  | Except.ok (v, _) => Except.ok v
  | Except.error e => Except.error e

end Correctness.Target.Go
