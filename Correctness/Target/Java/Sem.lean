import Leanto.IR.Eval
import Correctness.Target.Java.ToIR

/-!
# A value semantics for the Java AST (`Leanto/Backend/JavaAst.lean`)

The model, stated once:

* **Values are the IR's.** Generated Java keeps each value as the IR does (a
  `BigInteger` for a `Nat` or an `Int`, a `long` holding a fixed-width value's
  bits, an immutable `java.util.List`, an `Optional`, a record per structure and
  constructor, a lambda per closure: docs/end-to-end.md, "Java"), so a value of
  the semantics is an IR value. An unboxing cast `(long) e` denotes the value
  `e` denotes (JLS §5.1.8: unboxing a `Long` gives the `long` it holds).
* **A primitive is the IR's.** What an operator, a JDK method or a runtime
  function computes is not modelled here: a call of one is the IR primitive it
  is tagged with (`JExpr.prim op`), evaluated by the IR's own `evalPrim`; its
  spelling (`Form`) has no meaning. That correspondence is the trusted table of
  the Java backend (`Java.bPrim`), tested by running the conformance vectors
  through this evaluator and through the compiled Java (`tests/java-ast`), and
  proved for the runtime functions it calls in `Correctness/Runtime/Java*.lean`
  (link 4, Correctness/EndToEnd/JavaPrims.lean).
* **Control flow, scoping, binding and calls are Java's** (JLS §14 statements,
  §15.7 left-to-right evaluation, §15.12.4 method invocation, §15.23–24 the lazy
  `&&` and `||`, §15.27 a lambda captures the values of the locals it reads,
  which are effectively final: `pre`'s copies) and are written out here, one
  function per construct, with the same fuel and depth accounting as
  `Leanto/IR/Eval.lean` so that the two compare exactly
  (`Correctness/Target/Java/Check.lean`). A `switch` written as an expression,
  an `if (!c)`, the copies `pre` makes and an unwritten `continue` at the end of
  a loop body are spellings of the statement they decorate.

A user function is run from its tree when it has one (`JP`), else as the IR
declaration.
-/

namespace Correctness.Target.Java

open Leanto.IR Leanto.IR.Eval Leanto.Backend.Java.Ast
open Lean (Name)

/-- The functions that have a tree. -/
abbrev JP := Name → Option JFn

/-- Whether an arm is for constructor `k`. -/
def _root_.Leanto.Backend.Java.Ast.JArm.isCtor (k : String) : JArm → Bool
  | .mk c .. => c == k

/-- A tree without its outermost unboxing casts. -/
def stripJ : JExpr → JExpr
  | .cast _ e => stripJ e
  | e => e

/-- A statement without the copies written before it. -/
def stripS : JStmt → JStmt
  | .pre _ s => stripS s
  | s => s

mutual

def evalJE (jp : JP) : Nat → Env → JExpr → EvalM Val
  | 0, _, _ => depthExhausted
  | d + 1, env, e =>
    match stripJ e with
    | .var x _ => lookupVar env x
    | .known x _ => lookupVar env x
    | .lit l _ _ => pure (litVal l)
    | .call f _ args => do
      let vs ← args.mapM (evalJE jp d env)
      match jp f with
      | some jf => callJ jp d jf vs
      | none =>
        let p ← read
        match p.fns[f]? with
        | some dec => callFnD d dec vs
        | none => refuse s!"call of {f.toString}" "no function of that name in the program"
    | .prim .bool_and _ [a, b] => do
      -- Java's `&&` and `||` are lazy (JLS §15.23, §15.24), as the IR evaluator's are.
      if (← boolOf (← evalJE jp d env a)) then
        pure (.bool (← boolOf (← evalJE jp d env b)))
      else pure (.bool false)
    | .prim .bool_or _ [a, b] => do
      if (← boolOf (← evalJE jp d env a)) then pure (.bool true)
      else pure (.bool (← boolOf (← evalJE jp d env b)))
    | .prim op _ args => do
      let vs ← args.mapM (evalJE jp d env)
      evalPrim (applyValD d) op vs
    | .field e f _ => do fieldOf (← evalJE jp d env e) f
    -- a lambda runs as the IR it was checked against (`chkE_toIR`): its tree body erased
    | .lam ps ret body _ => pure (.fn ps ret (toIRB body) env)
    | .apply f _ args => do
      let fv ← evalJE jp d env f
      let vs ← args.mapM (evalJE jp d env)
      applyValD d fv vs
    | .construct ty c _ _ fs => do
      let vs ← fs.mapM fun (.mk f e) => do pure (f, ← evalJE jp d env e)
      pure (.rec_ ty c vs)
    | .cast .. => failWith "a cast is not an expression"

def callJ (jp : JP) : Nat → JFn → List Val → EvalM Val
  | 0, _, _ => depthExhausted
  | d + 1, jf, args => do
    tick
    if jf.params.length != args.length then
      failWith s!"{jf.name} takes {jf.params.length} arguments, given {args.length}"
    try
      let env := (jf.params.zip args).map fun ((n, t), v) => (n, coerce t v)
      runBodyJ jp d env jf.ret jf.body
    catch e =>
      throw { e with path := e.path ++ [jf.name.toString] }

def runBodyJ (jp : JP) : Nat → Env → Ty → List JStmt → EvalM Val
  | 0, _, _, _ => depthExhausted
  | d + 1, env, ret, body => do
    match ← execBlockJ jp d env body with
    | .ret v => pure (coerce ret v)
    | .next _ => failWith "a body ended without returning"
    | .cont _ => failWith "continue outside a loop"

def scopedBlockJ (jp : JP) : Nat → Env → Env → List JStmt → EvalM Flow
  | 0, _, _, _ => depthExhausted
  | d + 1, outer, inner, b => do
    let fl ← execBlockJ jp d inner b
    let trim (e : Env) := e.drop (e.length - outer.length)
    match fl with
    | .next e => pure (.next (trim e))
    | .cont e => pure (.cont (trim e))
    | .ret v => pure (.ret v)

def execBlockJ (jp : JP) : Nat → Env → List JStmt → EvalM Flow
  | _, env, [] => pure (.next env)
  | 0, _, _ :: _ => depthExhausted
  | d + 1, env, s :: rest => do
    match ← execStmtJ jp d env s with
    | .next env' => execBlockJ jp d env' rest
    | fl => pure fl

def execStmtJ (jp : JP) : Nat → Env → JStmt → EvalM Flow
  | 0, _, _ => depthExhausted
  | d + 1, env, st =>
    match stripS st with
    | .local x _ ty _ _ e => do
      tick
      pure (.next ((x, coerce ty (← evalJE jp d env e)) :: env))
    | .declare x .. => do
      tick
      pure (.next ((x, .undef) :: env))
    | .assign ts => do
      -- the values first, then the targets (the temporaries the printer writes)
      tick
      let vs ← ts.mapM fun t => do pure (t.x, ← evalJE jp d env t.e)
      let env' ← vs.foldlM (fun env (n, v) => assignVar env n v) env
      pure (.next env')
    | .if_ c t e | .ifNot c _ t e => do
      tick
      match ← evalJE jp d env c with
      | .bool true => scopedBlockJ jp d env env t
      | .bool false => scopedBlockJ jp d env env e
      | v => failWith s!"an if on {v.describe}"
    | .match_ scrut _ arms dflt _ => do
      tick
      let (c, fs) ← ctorOf (← evalJE jp d env scrut)
      match arms.find? (JArm.isCtor c) with
      | some (.mk _ binds _ _ body) =>
        let env' ← binds.foldlM (init := env) fun env (f, l) =>
          match fs.lookup f with
          | some v => pure ((l, v) :: env)
          | none => failWith s!"a match on {c} binds {f}, which it does not have"
        scopedBlockJ jp d env env' body
      | none =>
        match dflt with
        | some b => scopedBlockJ jp d env env b
        | none => failWith s!"no arm of the match matches {c}"
    | .loop body => runLoopJ jp d env body
    | .continue_ _ => pure (.cont env)
    | .ret e => do pure (.ret (← evalJE jp d env e))
    | .unreachable _ => failWith "an unreachable branch was reached"
    | .pre .. => failWith "copies are not a statement"

def runLoopJ (jp : JP) : Nat → Env → List JStmt → EvalM Flow
  | 0, _, _ => depthExhausted
  | d + 1, outer, body => do
    tick
    match ← scopedBlockJ jp d outer outer body with
    | .ret v => pure (.ret v)
    | .next e | .cont e => runLoopJ jp d e body

end

/-- Call the function `jf` of the Java program with `fuel` units, as `Eval.evalCall` does. -/
def evalCallJ (p : Program) (jp : JP) (jf : JFn) (args : List Val) (fuel : Nat := 100000000) :
    Except Fault Val :=
  match ((callJ jp (depthBound p fuel) jf args).run p).run { fuel } with
  | Except.ok (v, _) => Except.ok v
  | Except.error e => Except.error e

end Correctness.Target.Java
