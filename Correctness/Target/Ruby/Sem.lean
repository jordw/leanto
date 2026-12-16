import Leanto.IR.Eval
import Correctness.Target.Ruby.ToIR

/-!
# A value semantics for the Ruby AST (`Leanto/Backend/RubyAst.lean`)

The model, stated once (Java's, Correctness/Target/Java/Sem.lean, with Ruby's
differences):

* **Values are the IR's.** Inside generated code a Ruby value is the IR's (an
  `Integer` for a `Nat`, an `Int` and a fixed-width value, a chain of
  `Rt::Cons` cells ending in `nil` for a `List`, an `Array` for an `Array`,
  `Rt::NONE` or `Rt::Some` for an `Option`, a frozen two-element `Array` for a
  pair, a `Data` per structure and constructor, a `Proc` per closure:
  runtime/rb/lib/leanto/runtime.rb, "Lists and options"), so a value of the
  semantics is an IR value.
* **A primitive is the IR's.** What an operator, a core method or a runtime
  function computes is not modelled here: a call of one is the IR primitive it
  is tagged with (`RExpr.prim op`), evaluated by the IR's own `evalPrim`; its
  spelling (`Form`) has no meaning. That correspondence is the trusted table of
  the Ruby backend (`Ruby.bPrim`), tested by the conformance vectors through
  the generated Ruby, and proved for the runtime functions it calls in
  Correctness/Runtime/Ruby*.lean (link 4, Correctness/EndToEnd/RubyPrims.lean).
  A function value passed as a block (`{ |x| e }`, `Piece.fn`) is the lambda it
  is written from: its body is one expression, with no `return` in it.
* **Control flow, scoping, binding and calls are Ruby's** (the Ruby language
  reference, doc/syntax/control_expressions.rdoc, methods.rdoc,
  calling_methods.rdoc), written out here one function per construct with the
  same fuel and depth accounting as `Leanto/IR/Eval.lean`, so that the two
  compare exactly (`Correctness/Target/Ruby/Check.lean`):
  - arguments are evaluated left to right; a method's parameters are bound to
    the argument values as they are;
  - `if c … else … end`: only `nil` and `false` are false, every other value
    true. The semantics takes the IR's `boolOf`, which agrees on the booleans
    and fails on any other value: wherever the semantics returns, the
    condition was a boolean and Ruby took the same branch;
  - `&&` and `||` evaluate their right operand only when the left one does not
    decide (the IR's lazy `bool_and`/`bool_or`, on booleans);
  - `a, b = e, f` evaluates every right side before it assigns;
  - `return e` and an implicit return (`e` as the body's last expression) end
    the method or lambda they are written in; `next` in a `while true` loop or
    in a `loop do` block starts the next iteration; a `return` in a `loop do`
    block returns from the method (a block is not a lambda);
  - a lambda value (`->(x) { … }`) is represented by the IR closure of its
    erased body (`toIRB`, as Java's), which a primitive taking a function
    applies with the IR's `applyValD`; a call of the lambda as Ruby runs it
    (arity check, parameters bound as they are, its `x = Rt.as_list(x)` lines,
    its body) is `runLamR`, and `Check.lean` proves the two equal for every
    lambda the check accepts (`ruby_lambda_eq_ir`). `RubyCheck.capturesOk`
    makes Ruby's capture by reference agree with the IR's copy;
  - a `match` is written `if x.nil?` (a list), `if x.equal?(Rt::NONE)` (an
    option), `x.is_a?(Rt::Ok)` (an `Except`) or `case x when C` (a structure
    or union); on a value of the matched type, each picks the IR's arm
    (`ctorOf`), and the semantics fails on any other value.
* **A value is bound as it is.** A method's parameters are bound to the
  argument values, a local to its value, and `return e` returns `e`'s value
  (Ruby converts nothing). A conversion node (`coerce`, written `Rt.as_list(e)`
  or `Rt.as_array(e)`) is the runtime function it calls, quoted below
  (`rbAsList`, `rbAsArray`). The IR binds through `Eval.coerce` instead (a list
  bound at an array type becomes an array, and back; a `Nat` bound at a fixed
  width is wrapped): `RubyCheck.bindsOk` accepts a tree only where the two
  agree, which `Check.lean` proves.
* **A `declare`** writes nothing: a Ruby local assigned in a branch exists after
  it, and the IR never reads one before it is assigned (`.undef`).

A user function is run from its tree when it has one (`RP`), else as the IR
declaration.
-/

namespace Correctness.Target.Ruby

open Leanto.IR Leanto.IR.Eval Leanto.Backend.Ruby.Ast
open Lean (Name)

/-- The functions that have a tree. -/
abbrev RP := Name → Option RFn

/-- Whether an arm is for constructor `k`. -/
def _root_.Leanto.Backend.Ruby.Ast.RArm.isCtor (k : String) : RArm → Bool
  | .mk c .. => c == k

/-- A tree without its outermost conversions. -/
def stripR : RExpr → RExpr
  | .coerce _ _ e => stripR e
  | e => e

/-- The outermost conversions of a tree, outermost first. -/
def convsOf : RExpr → List (Bool × String)
  | .coerce arr fn e => (arr, fn) :: convsOf e
  | _ => []

-- model: an IR value is a Ruby value as the header says: `x.is_a?(Array)` (Ruby docs,
-- Object#is_a?) is true exactly of the IR's arrays, and a list is a chain of `Rt::Cons`
-- cells ending in `nil`.

/- source: runtime/rb/lib/leanto/runtime.rb
    def as_list(xs) = xs.is_a?(Array) ? list_of_array(xs) : xs
-/
/-- `Rt.as_list` (`list_of_array` makes the chain of an array's elements:
Correctness/Runtime/RubyBoundary.lean, `listOfArray_eq`). -/
def rbAsList : Val → Val
  | .array xs => .list xs.toList
  | v => v

/- source: runtime/rb/lib/leanto/runtime.rb
    def as_array(xs) = xs.is_a?(Array) ? xs : array_of_list(xs)
-/
/-- `Rt.as_array` of a sequence (`array_of_list` makes the array of a chain's elements:
`arrayOfList_eq`). Of any other value it is outside the semantics: `nil` is `()` as well as
the empty list, so `as_array(nil)` is `[]` either way, and the checker converts only a
value that is a sequence. -/
def rbAsArray : Val → EvalM Val
  | .array xs => pure (.array xs)
  | .list xs => pure (.array xs.toArray)
  | v => refuse s!"Rt.as_array of {v.describe}" "outside the Ruby semantics: only a sequence is converted"

/-- Whether `fn` names the runtime function `name` (`Rt.name`, as the tree prints it). -/
abbrev isConv (fn name : String) : Bool := isConvFn fn name

/-- A conversion node: the runtime function it calls. -/
def convR : Bool × String → Val → EvalM Val
  | (false, fn), v =>
    if isConv fn "as_list" then pure (rbAsList v)
    else refuse s!"conversion {fn}" "outside the Ruby semantics"
  | (true, fn), v =>
    if isConv fn "as_array" then rbAsArray v
    else refuse s!"conversion {fn}" "outside the Ruby semantics"

/-- The conversions `cs` (outermost first) of a value. -/
def applyConvs : List (Bool × String) → Val → EvalM Val
  | [], v => pure v
  | c :: cs, v => do convR c (← applyConvs cs v)

mutual

def evalRE (rp : RP) : Nat → Env → RExpr → EvalM Val
  | 0, _, _ => depthExhausted
  | d + 1, env, e => do
    -- a conversion is evaluated with its operand, at its depth
    let v ← match stripR e with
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
    | .prim .bool_and _ [a, b] => do
      if (← boolOf (← evalRE rp d env a)) then
        pure (.bool (← boolOf (← evalRE rp d env b)))
      else pure (.bool false)
    | .prim .bool_or _ [a, b] => do
      if (← boolOf (← evalRE rp d env a)) then pure (.bool true)
      else pure (.bool (← boolOf (← evalRE rp d env b)))
    | .prim op _ args => do
      let vs ← args.mapM (evalRE rp d env)
      evalPrim (applyValD d) op vs
    | .field e f _ => do fieldOf (← evalRE rp d env e) f
    -- a lambda runs as the IR it was checked against (`chkE_toIR`): its tree body erased
    | .lam ps ret _ _ body => pure (.fn ps ret (toIRB body) env)
    | .apply f args => do
      let fv ← evalRE rp d env f
      let vs ← args.mapM (evalRE rp d env)
      applyValD d fv vs
    | .construct ty c _ fs => do
      let vs ← fs.mapM fun (.mk f _ e) => do pure (f, ← evalRE rp d env e)
      pure (.rec_ ty c vs)
    | .coerce .. => failWith "a conversion is not an expression"
    applyConvs (convsOf e) v

def callR (rp : RP) : Nat → RFn → List Val → EvalM Val
  | 0, _, _ => depthExhausted
  | d + 1, rf, args => do
    tick
    if rf.params.length != args.length then
      failWith s!"{rf.name} takes {rf.params.length} arguments, given {args.length}"
    try
      let env := (rf.params.zip args).map fun ((n, _), v) => (n, v)
      runBodyR rp d env rf.ret rf.body
    catch e =>
      throw { e with path := e.path ++ [rf.name.toString] }

def runBodyR (rp : RP) : Nat → Env → Ty → List RStmt → EvalM Val
  | 0, _, _, _ => depthExhausted
  | d + 1, env, _, body => do
    match ← execBlockR rp d env body with
    | .ret v => pure v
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
    | .local x _ _ _ e => do
      tick
      pure (.next ((x, ← evalRE rp d env e) :: env))
    | .declare x _ => do
      tick
      pure (.next ((x, .undef) :: env))
    | .assign ts => do
      -- every right side first, then the targets (Ruby's multiple assignment)
      tick
      let vs ← ts.mapM fun t => do pure (t.x, ← evalRE rp d env t.e)
      let env' ← vs.foldlM (fun env (n, v) => assignVar env n v) env
      pure (.next env')
    | .if_ c t e => do
      tick
      match ← evalRE rp d env c with
      | .bool true => scopedBlockR rp d env env t
      | .bool false => scopedBlockR rp d env env e
      | v => failWith s!"an if on {v.describe}"
    | .match_ scrut _ arms dflt _ => do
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
    | .loop _ body => runLoopR rp d env body
    | .continue_ => pure (.cont env)
    | .ret _ e => do pure (.ret (← evalRE rp d env e))
    | .unreachable _ => failWith "an unreachable branch was reached"

def runLoopR (rp : RP) : Nat → Env → List RStmt → EvalM Flow
  | 0, _, _ => depthExhausted
  | d + 1, outer, body => do
    tick
    match ← scopedBlockR rp d outer outer body with
    | .ret v => pure (.ret v)
    | .next e | .cont e => runLoopR rp d e body

end

/-- **A call of a Ruby lambda**, as Ruby runs it: `->(ids) { id = fn(id) …; body }` closed
over `env`, called with `args`. Ruby checks the arity (a lambda's `ArgumentError`), binds
each parameter to its argument as it is, runs the conversion lines (`conv`: each parameter
named there is rebound to the runtime function of it, `convR`), then the body; the captured
locals come first, as in the IR's `applyValD` (`capturesOk` keeps a lambda from reading a
captured local a parameter shadows). The semantics represents a lambda value by the IR
closure of its erased body (`evalRE`'s `.lam`); `Check.lean` proves, for every lambda the
check accepts, that applying that closure is this run (`ruby_lambda_eq_ir`). -/
def runLamR (rp : RP) : Nat → List (String × Ty) → Ty → List String → List (String × String) →
    List RStmt → Env → List Val → EvalM Val
  | 0, _, _, _, _, _, _, _ => depthExhausted
  | d + 1, ps, ret, ids, conv, body, env, args => do
    tick
    if ps.length != args.length then
      failWith s!"a closure takes {ps.length} arguments, given {args.length}"
    let bound ← ((ps.zip ids).zip args).mapM fun (((n, _), id), v) =>
      match conv.lookup id with
      | some fn => do pure (n, ← convR (!isConv fn "as_list", fn) v)
      | none => pure (n, v)
    runBodyR rp d (env ++ bound) ret body

/-- The values `vs` bound at the types `ts` as the IR binds them (`coerce`), each in turn;
values past the last type as they are. -/
def coerceTs : List Ty → List Val → List Val
  | t :: ts, v :: vs => coerce t v :: coerceTs ts vs
  | [], vs => vs
  | _ :: _, [] => []

/-- Call the function `rf` of the Ruby program with `fuel` units, as `Eval.evalCall` does.
The arguments arrive as the exported wrapper passes them: each in the form inside generated
code at its parameter's type (`coerceTs`: a `List` argument a chain of cells, an `Array` one
an array; the wrapper's conversions are Correctness/Runtime/RubyBoundary.lean's). -/
def evalCallR (p : Program) (rp : RP) (rf : RFn) (args : List Val) (fuel : Nat := 100000000) :
    Except Fault Val :=
  match ((callR rp (depthBound p fuel) rf (coerceTs (rf.params.map (·.2)) args)).run p).run { fuel } with
  | Except.ok (v, _) => Except.ok v
  | Except.error e => Except.error e

end Correctness.Target.Ruby
