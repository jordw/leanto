import Leanto.IR.Eval
import Correctness.Target.Py.ToIR

/-!
# A value semantics for the Python AST (`Leanto/Backend/PyAst.lean`)

The model, stated once:

* **Values are the IR's.** Inside generated code, Python mirrors the IR's values
  (docs/end-to-end.md, Python): a list is a chain of `rt.Cons` cells ending in
  `rt.NIL`, an array a `tuple`, an option `rt.Some(v)` or `None`, an `Except`
  `rt.Ok`/`rt.Error`, a pair a 2-`tuple`, a structure or constructor a frozen
  dataclass, `Nat` and `Int` Python's `int` (unbounded: the Python language
  reference, "Integers"). None of them is ever updated in place: a tuple and a
  cons cell are immutable, and the runtime's `..._owned` functions write only
  into a host list (a `rt.Owned`) that nothing else holds (Leanto/Own.lean), so
  an update denotes the IR's functional update.
* **A primitive is its tag.** A call of a runtime function or a host operator is
  the IR primitive it is tagged with (`PExpr.prim op`), evaluated by the IR's own
  `evalPrim`; its spelling (`PyE`) has no meaning here. That correspondence is the
  trusted table of the Python backend, tested by running the conformance vectors
  through the compiled Python (lane `py`) and proved per primitive against the
  runtime's code (link 4, Correctness/EndToEnd/PyPrims.lean).
* **Binding converts nothing.** `x = e` binds `e`'s value, and a call binds its
  arguments' values to the parameters (the Python language reference, "Assignment
  statements", "Calls"): unlike the IR, which converts at a binding (`Eval.coerce`),
  so the evaluator below does not. Where the printer spells a conversion
  (`PExpr.coerce`: `rt.as_list`, `rt.as_array`), it is `coerce`, evaluated with its
  operand (it is a runtime call, no IR step); the checker accepts one only as a
  bound value (Leanto/Backend/PyCheck.lean, `chkBound`) and otherwise proves the
  IR's conversion has nothing to do (`Kind`).
* **A function value is the IR closure of its body.** A Python `lambda` or local
  `def` resolves its free variables when it runs (the Python language reference,
  "Naming and binding", "Resolution of names"); the IR's closures copy them when
  made. The end-to-end check (`capturesOk`) accepts only closures that no later
  binding can reach (no captured variable assigned; one bound in a loop passed as
  a default argument), and the checker accepts a closure only when its parameters'
  types are ones the IR's conversion leaves alone and its body checks (`chkB`): then
  its body, run by Python with what it is called with, does what the IR closure's
  does (this file's theorem, for its body), which is what this clause assumes.
* **Control flow, binding and calls are Python's**: `x = e` binds or rebinds, an
  `if`/`match` branch is a block (Python has no block scope, the IR's
  blocks do: the two agree because the printer gives each binding a Python name
  of its own, the `id` of `let_`, so a name a branch binds is not one the code
  after it reads), `while True:` repeats until a `return`,
  `continue` starts the next iteration, `and` and `or` are lazy (the Python
  language reference, "Boolean operations"). They are written out here as the
  Python evaluator, one function per construct, with the same fuel and depth
  accounting as `Leanto/IR/Eval.lean` so that the two compare exactly
  (`Correctness/Target/Py/Check.lean`).

The layout the printer chooses (an early-return `if`, a negated condition, a
`match` as an `if` or a `match` statement, the arm's `pre` lines) is spelling:
the semantics is of the tree node, and the printer's text is checked to be the
tree's by tests/py-ast (Python's own `ast` module parses it back).
-/

namespace Correctness.Target.Py

open Leanto.IR Leanto.IR.Eval Leanto.Backend.Python Leanto.Backend.Python.Ast
open Lean (Name)

/-- The functions that have a tree. -/
abbrev PP := Name → Option PFn

/-- Whether an arm is for constructor `k`. -/
def _root_.Leanto.Backend.Python.Ast.PArm.isCtor (k : String) : PArm → Bool
  | .mk c .. => c == k

/-- A bound value (a `let`'s, an argument's), evaluated by `ev`: as it is, or as the
tree converts it (`rt.as_list(e)`: the IR's `coerce`, a runtime call and no step of
the IR's). -/
def boundP (ev : PExpr → EvalM Val) : PExpr → EvalM Val
  | .coerce t _ r => do pure (coerce t (← ev r))
  | r => ev r

mutual

def evalPE (gp : PP) : Nat → Env → PExpr → EvalM Val
  | 0, _, _ => depthExhausted
  | d + 1, env, e =>
    match e with
    | .var x _ => lookupVar env x
    | .lit l _ => pure (litVal l)
    | .call f _ args => do
      let vs ← args.mapM (boundP (evalPE gp d env))
      match gp f with
      | some pf => callP gp d pf vs
      | none =>
        let p ← read
        match p.fns[f]? with
        | some dec => callFnD d dec vs
        | none => refuse s!"call of {f.toString}" "no function of that name in the program"
    | .prim .bool_and _ _ [a, b] => do
      -- Python's `and` and `or` are lazy, as the IR evaluator's are.
      if (← boolOf (← evalPE gp d env a)) then
        pure (.bool (← boolOf (← evalPE gp d env b)))
      else pure (.bool false)
    | .prim .bool_or _ _ [a, b] => do
      if (← boolOf (← evalPE gp d env a)) then pure (.bool true)
      else pure (.bool (← boolOf (← evalPE gp d env b)))
    | .prim op _ _ args => do
      let vs ← args.mapM (evalPE gp d env)
      evalPrim (applyValD d) op vs
    | .field e f _ => do fieldOf (← evalPE gp d env e) f
    -- a function value is the IR closure of its body (`chkE_toIR`)
    | .lam ps ret body _ => pure (.fn ps ret (toIRB body) env)
    | .apply f _ args => do
      let fv ← evalPE gp d env f
      let vs ← args.mapM (evalPE gp d env)
      applyValD d fv vs
    | .construct ty c _ fs => do
      let vs ← fs.mapM fun (.mk f e) => do pure (f, ← evalPE gp d env e)
      pure (.rec_ ty c vs)
    -- the conversion the IR makes at a binding (`chkBound`)
    | .coerce ty _ e => do pure (coerce ty (← evalPE gp d env e))

def callP (gp : PP) : Nat → PFn → List Val → EvalM Val
  | 0, _, _ => depthExhausted
  | d + 1, pf, args => do
    tick
    if pf.params.length != args.length then
      failWith s!"{pf.name} takes {pf.params.length} arguments, given {args.length}"
    try
      -- Python binds the arguments as they are (no `coerce`)
      let env := (pf.params.zip args).map fun ((n, _), v) => (n, v)
      runBodyP gp d env pf.ret pf.body
    catch e =>
      throw { e with path := e.path ++ [pf.name.toString] }

def runBodyP (gp : PP) : Nat → Env → Ty → List PStmt → EvalM Val
  | 0, _, _, _ => depthExhausted
  | d + 1, env, _ret, body => do
    -- Python returns the value as it is (the IR converts it: `chkS`'s `ret` proves it need not)
    match ← execBlockP gp d env body with
    | .ret v => pure v
    | .next _ => failWith "a body ended without returning"
    | .cont _ => failWith "continue outside a loop"

def scopedBlockP (gp : PP) : Nat → Env → Env → List PStmt → EvalM Flow
  | 0, _, _, _ => depthExhausted
  | d + 1, outer, inner, b => do
    let fl ← execBlockP gp d inner b
    let trim (e : Env) := e.drop (e.length - outer.length)
    match fl with
    | .next e => pure (.next (trim e))
    | .cont e => pure (.cont (trim e))
    | .ret v => pure (.ret v)

def execBlockP (gp : PP) : Nat → Env → List PStmt → EvalM Flow
  | _, env, [] => pure (.next env)
  | 0, _, _ :: _ => depthExhausted
  | d + 1, env, s :: rest => do
    match ← execStmtP gp d env s with
    | .next env' => execBlockP gp d env' rest
    | fl => pure fl

def execStmtP (gp : PP) : Nat → Env → PStmt → EvalM Flow
  | 0, _, _ => depthExhausted
  | d + 1, env, st =>
    match st with
    | .let_ x _ _ _ _ e => do
      tick
      pure (.next ((x, ← boundP (evalPE gp d env) e) :: env))
    | .declare x .. => do
      tick
      pure (.next ((x, .undef) :: env))
    | .assign ts => do
      tick
      let vs ← ts.mapM fun t => do pure (t.x, ← evalPE gp d env t.e)
      let env' ← vs.foldlM (fun env (n, v) => assignVar env n v) env
      pure (.next env')
    | .if_ c t e _ => do
      tick
      match ← evalPE gp d env c with
      | .bool true => scopedBlockP gp d env env t
      | .bool false => scopedBlockP gp d env env e
      | v => failWith s!"an if on {v.describe}"
    | .match_ scrut _ arms dflt _ _ => do
      tick
      let (c, fs) ← ctorOf (← evalPE gp d env scrut)
      match arms.find? (PArm.isCtor c) with
      | some (.mk _ binds _ _ body) =>
        let env' ← binds.foldlM (init := env) fun env (f, l) =>
          match fs.lookup f with
          | some v => pure ((l, v) :: env)
          | none => failWith s!"a match on {c} binds {f}, which it does not have"
        scopedBlockP gp d env env' body
      | none =>
        match dflt with
        | some b => scopedBlockP gp d env env b
        | none => failWith s!"no arm of the match matches {c}"
    | .loop body => runLoopP gp d env body
    | .continue_ => pure (.cont env)
    | .ret e => do pure (.ret (← evalPE gp d env e))
    | .unreachable _ => failWith "an unreachable branch was reached"

def runLoopP (gp : PP) : Nat → Env → List PStmt → EvalM Flow
  | 0, _, _ => depthExhausted
  | d + 1, outer, body => do
    tick
    match ← scopedBlockP gp d outer outer body with
    | .ret v => pure (.ret v)
    | .next e | .cont e => runLoopP gp d e body

end

/-- Call the function `pf` of the Python program with `fuel` units, as `Eval.evalCall` does. -/
def evalCallP (p : Program) (gp : PP) (pf : PFn) (args : List Val) (fuel : Nat := 100000000) :
    Except Fault Val :=
  match ((callP gp (depthBound p fuel) pf args).run p).run { fuel } with
  | Except.ok (v, _) => Except.ok v
  | Except.error e => Except.error e

end Correctness.Target.Py
