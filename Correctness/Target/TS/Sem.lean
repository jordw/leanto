import Leanto.Backend.TSAst
import Leanto.Backend.Common
import Correctness.Runtime.TS
import Correctness.Target.TS.Host
import Correctness.Target.TS.Cursor
import Std.Data.HashMap

/-!
# A semantics of the TypeScript subset leanto emits (proofs-0.8, link 3)

An evaluator for the tree of `Leanto/Backend/TSAst.lean`, in the style of the
IR evaluator (`Leanto/IR/Eval.lean`): every function takes a depth index first
and recurses structurally on it (`0` is the out-of-budget case), so the whole
mutual block is total. A fault (a `TypeError`, a `throw`, an unbound name, the
budget) is `none`; the evaluator is executable (`tests/target-ts/` runs it).

Values (`TVal`) are those of the host: `bigint` (`big`), `number` (`num`; array
lengths and indices only), booleans, strings, `undefined`, `null`, arrays and
objects. An object is its optional union `tag` and its properties by name.

What is *modelled* (trusted, each marked `-- model:`):
* the host's operators on values (`binOp`, `strictEq`, `unOp`): ECMAScript
  `+ - *` on `bigint` and string `+`, `===` on primitives (and `false`
  between values of different types), `<`/`<=` on `bigint`;
* runtime calls (`rtCall`): each is the Lean function
  `Correctness/Runtime/TS.lean` proves equal to the Lean primitive it stands
  for; a runtime function not modelled there is a fault, so a program that
  calls one is outside every theorem;
* block scoping: `const`/`let` bind in the block, a block's bindings end with
  it, `switch` falls through without `break`, `continue` goes to the loop's
  start (ECMAScript, block statements, `switch`, `while`);
* array reads `a[Number(i)]` at a `bigint` index (`numIndexOf`), and the non-null
  assertion `e!`, which compiles to `e`;
* assignment to a `const` is not checked here: the translator never assigns to
  a name it binds with `const` (its own check), and `tsc` rejects it besides.
-/

namespace Correctness.Target.TS

open Leanto.Backend.TS.Ast
open Lean (Name)

/-- The bindings in scope, innermost first. -/
abbrev Env := List (String × TVal)

/-- How a statement ends. -/
inductive Flow where
  | next (env : Env)
  | ret (v : TVal)
  | cont (env : Env)
  | brk (env : Env)

/-- A program: its translated functions by name. -/
structure TProg where
  fns : Std.HashMap Name TFn

/-! ## Host operators -/

-- model: ECMAScript `===` (IsStrictlyEqual): equal primitives of one type are equal,
-- values of different types are not; two arrays or two objects compare by identity,
-- which the model does not have, so it is a fault.
def strictEq : TVal → TVal → Option Bool
  | .big a, .big b => some (decide (a = b))
  | .num a, .num b => some (decide (a = b))
  | .bool a, .bool b => some (a == b)
  | .str a, .str b => some (a == b)
  | .undef, .undef => some true
  | .null, .null => some true
  | .arr _, .arr _ | .arr _, .obj _ _ | .obj _ _, .arr _ | .obj _ _, .obj _ _ => none
  | _, _ => some false

-- model: ECMAScript binary operators on the types the subset uses: `+ - *` on `bigint`
-- are exact (H1, Correctness/Runtime/HostTS.lean), `+` on strings concatenates, `+` on
-- `number` adds exactly while the sum is below 2^53 (IEEE 754 binary64 represents every
-- integer up to 2^53, ECMA-262 Number::add rounds to nearest; above it the model has no
-- value), `<` and `<=` on `bigint` are the order of the integers.
def binOp : BinOp → TVal → TVal → Option TVal
  | .add, .big a, .big b => some (.big (a + b))
  | .add, .str a, .str b => some (.str (a ++ b))
  | .add, .num a, .num b => if a + b < 2 ^ 53 then some (.num (a + b)) else none
  | .sub, .big a, .big b => some (.big (a - b))
  | .mul, .big a, .big b => some (.big (a * b))
  | .eqq, a, b => (strictEq a b).map .bool
  | .neq, a, b => (strictEq a b).map (.bool ∘ not)
  | .lt, .big a, .big b => some (.bool (decide (a < b)))
  | .le, .big a, .big b => some (.bool (decide (a ≤ b)))
  | _, _, _ => none

-- model: ECMAScript unary `!` on a boolean and unary `-` on a `bigint`.
def unOp : UnOp → TVal → Option TVal
  | .not, .bool b => some (.bool !b)
  | .neg, .big a => some (.big (-a))
  | _, _ => none

/-- Runtime calls: the Lean functions `Correctness/Runtime/TS.lean` transcribes from
`runtime/ts/runtime.ts` and proves equal to Lean's primitives. Any other runtime
function, and `rt.unreachable`/`rt.badTag` (which throw), is a fault. -/
def rtCall : String → List TVal → Option TVal
  -- `rt.nil()` returns the empty chain (Correctness/Runtime/TSCons.lean, `nil`)
  | "nil", [] => some (chainOf [])
  | "natSub", [.big a, .big b] => some (.big (Correctness.Runtime.TS.natSub a b))
  | "natDiv", [.big a, .big b] => some (.big (Correctness.Runtime.TS.natDiv a b))
  | "natMod", [.big a, .big b] => some (.big (Correctness.Runtime.TS.natMod a b))
  | "intDiv", [.big a, .big b] => some (.big (Correctness.Runtime.TS.intDiv a b))
  | "intMod", [.big a, .big b] => some (.big (Correctness.Runtime.TS.intMod a b))
  | "intToNat", [.big a] => some (.big (Correctness.Runtime.TS.intToNat a))
  | "intNatAbs", [.big a] => some (.big (Correctness.Runtime.TS.intNatAbs a))
  | "sintDiv", [.big a, .big b] => some (.big (Correctness.Runtime.TS.sintDiv a b))
  | "sintMod", [.big a, .big b] => some (.big (Correctness.Runtime.TS.sintMod a b))
  | "sintToNat", [.big a] => some (.big (Correctness.Runtime.TS.sintToNat a))
  -- the list cursors (Cursor.lean, transcribed)
  | "listDone", [xs, i] => listDoneT xs i
  | "listAt", [xs, i] => listAtT xs i
  | "listDrop", [xs, i] => listDropT xs i
  | _, _ => none

-- model: ECMAScript `BigInt.asUintN(bits, bigint)` (ECMA-262, BigInt.asUintN): ℤ(ℝ(bigint)
-- modulo 2^bits), for a non-negative integer `bits`. Any other global call is a fault.
def gcallOf : String → List TVal → Option TVal
  | "BigInt.asUintN", [.num b, .big x] => some (.big (x % 2 ^ b))
  -- model: ECMAScript `BigInt.asIntN(bits, bigint)` (ECMA-262, BigInt.asIntN): the residue of ℝ(bigint)
  -- modulo 2^bits, less 2^bits when it is at least 2^(bits-1) (`HostTS.asIntN`).
  | "BigInt.asIntN", [.num b, .big x] => some (.big (Correctness.Runtime.HostTS.asIntN b x))
  | _, _ => none

-- model: ECMAScript property reads: an own property of an object by name, `length` of an
-- array (a `number`), the `tag` of a tagged object, `slice(k)` of an array (the elements
-- from `k` on), `a[i]` of an array (`undefined` out of range), and `k in o`.
def memberOf : TVal → String → Option TVal
  | .obj _ fs, f => fs.lookup f
  | _, _ => none

def propOf : TVal → String → Option TVal
  | .arr xs, "length" => some (.num xs.length)
  | _, _ => none

def methodOf : TVal → String → List TVal → Option TVal
  | .arr xs, "slice", [.num k] => some (.arr (xs.drop k))
  | _, _, _ => none

def indexOf : TVal → TVal → Option TVal
  | .arr xs, .num i => some (xs[i]?.getD .undef)
  | _, _ => none

-- model: `a[Number(i)]`, an array read at a `bigint` index `i ≥ 0`: the element at `i`, or
-- `undefined` past the end. An array's length is below 2^32 (ECMA-262, Array exotic objects,
-- ArraySetLength), and `Number` of a `bigint` rounds to nearest (H6), monotonically and exactly
-- below 2^53: an `i` below the length is read exactly, and one at or past it reads a number at
-- or past it, so `undefined`. (The model's arrays carry no length bound, as in
-- `hostOf .array_get_d`.)
def numIndexOf : TVal → TVal → Option TVal
  | .arr xs, .big n => if 0 ≤ n then some (xs[n.toNat]?.getD .undef) else none
  | _, _ => none

def tagOfV : TVal → Option TVal
  | .obj (some t) _ => some (.str t)
  | _ => none

def inV (k : String) : TVal → Option TVal
  | .obj _ fs => some (.bool (fs.any (·.1 == k)))
  | _ => none

/-! ## Higher-order runtime functions with an arrow written in place

`rt.listMap((x: T): R => body, xs)` and `rt.listFoldl((a: A, x: T): R => body, init, xs)`
(a `hof` node). The arrow is called by the runtime function with the environment of the call
(the arrow's scope, ECMA-262 arrow function definitions); an expression body assigns nothing, so
every call sees the same bindings. The tree evaluator has no function value: the runtime
function is transcribed below with its function operand a Lean function, which `evalE`
gives as "evaluate `body` with the parameters bound before the environment of the call". -/

/- source: runtime/ts/runtime.ts
export function listOfArray<A>(xs: readonly A[]): List<A> {
  let out: List<A> = NIL;
  for (let i = xs.length - 1; i >= 0; i--) out = { tag: "cons", head: xs[i] as A, tail: out };
  return out;
}
-/

/- source: runtime/ts/runtime.ts
export function listMap<A, B>(f: (a: A) => B, xs: Seq<A>): Seq<B> {
  if (Array.isArray(xs)) return (xs as readonly A[]).map((x) => f(x));
  const out: B[] = [];
  for (let c = xs as List<A>; c.tag === "cons"; c = c.tail) out.push(f(c.head));
  return listOfArray(out);
}
-/

/- source: runtime/ts/runtime.ts
export function listFoldl<A, B>(f: (b: B, a: A) => B, init: B, xs: Seq<A>): B {
  let acc = init;
  if (Array.isArray(xs)) { for (const x of xs as readonly A[]) acc = f(acc, x); return acc; }
  for (let c = xs as List<A>; c.tag === "cons"; c = c.tail) acc = f(acc, c.head);
  return acc;
}
-/

/-- `listMap`'s loop over a chain: `f` of each cell's head, in order, until a value whose tag
is not `"cons"` (a cell with other properties is not modelled: a fault). -/
def mapCells (f : TVal → Option TVal) : TVal → Option (List TVal)
  | .obj (some "cons") [("head", h), ("tail", t)] => do
    let y ← f h
    let ys ← mapCells f t
    some (y :: ys)
  | .obj (some "cons") _ => none
  | _ => some []

/-- `listMap(f, xs)`: the loop's results as a chain (`listOfArray`, which builds `chainOf`
from the last element back). The array branch is not modelled (a fault): a list is a chain. -/
def listMapT (f : TVal → Option TVal) : TVal → Option TVal
  | .arr _ => none
  | xs => (mapCells f xs).map chainOf

/-- `listFoldl`'s loop over a chain: `acc = f(acc, c.head)` for each cell, in order. -/
def foldCells (f : TVal → TVal → Option TVal) : TVal → TVal → Option TVal
  | acc, .obj (some "cons") [("head", h), ("tail", t)] => do foldCells f (← f acc h) t
  | _, .obj (some "cons") _ => none
  | acc, _ => some acc

/-- `listFoldl(f, init, xs)`; the array branch is not modelled (a fault). -/
def listFoldlT (f : TVal → TVal → Option TVal) (init : TVal) : TVal → Option TVal
  | .arr _ => none
  | xs => foldCells f init xs

/- source: runtime/ts/runtime.ts
export function listAll<A>(xs: Seq<A>, p: (a: A) => boolean): boolean {
  if (Array.isArray(xs)) return (xs as readonly A[]).every((x) => p(x));
  for (let c = xs as List<A>; c.tag === "cons"; c = c.tail) if (!p(c.head)) return false;
  return true;
}
-/

/- source: runtime/ts/runtime.ts
export function listAny<A>(xs: Seq<A>, p: (a: A) => boolean): boolean {
  if (Array.isArray(xs)) return (xs as readonly A[]).some((x) => p(x));
  for (let c = xs as List<A>; c.tag === "cons"; c = c.tail) if (p(c.head)) return true;
  return false;
}
-/

/- source: runtime/ts/runtime.ts
export function listFilter<A>(p: (a: A) => boolean, xs: Seq<A>): Seq<A> {
  return sameKind(xs, elems(xs).filter((x) => p(x)));
}
-/

/- source: runtime/ts/runtime.ts
function elems<A>(xs: Seq<A>): readonly A[] {
  return Array.isArray(xs) ? (xs as readonly A[]) : arrayOfList(xs as List<A>);
}
-/

/- source: runtime/ts/runtime.ts
function sameKind<A, B>(like: Seq<A>, ys: B[]): Seq<B> {
  return Array.isArray(like) ? ys : listOfArray(ys);
}
-/

/- source: runtime/ts/runtime.ts
export function arrayOfList<A>(xs: List<A>): A[] {
  const out: A[] = [];
  for (let c = xs; c.tag === "cons"; c = c.tail) out.push(c.head);
  return out;
}
-/

/- source: runtime/ts/runtime.ts
export function listFilterMap<A, B>(f: (a: A) => Option<B>, xs: Seq<A>): Seq<B> {
  const out: B[] = [];
  for (const x of elems(xs)) {
    const y = f(x);
    if (y.tag === "some") out.push(y.val);
  }
  return sameKind(xs, out);
}
-/

/- source: runtime/ts/runtime.ts
export function listFind<A>(p: (a: A) => boolean, xs: Seq<A>): Option<A> {
  if (Array.isArray(xs)) {
    for (const x of xs as readonly A[]) if (p(x)) return { tag: "some", val: x };
    return NONE;
  }
  for (let c = xs as List<A>; c.tag === "cons"; c = c.tail) if (p(c.head)) return { tag: "some", val: c.head };
  return NONE;
}
-/

/- source: runtime/ts/runtime.ts
export function optionMapT<A, B>(f: (a: A) => B, o: Option<A>): Option<B> {
  return o.tag === "none" ? NONE : { tag: "some", val: f(o.val) };
}
-/

/-- `listAll`'s loop over a chain: `false` at the first head `p` is `false` of (a result that is
not a boolean is not modelled: a fault). -/
def allCells (p : TVal → Option TVal) : TVal → Option Bool
  | .obj (some "cons") [("head", h), ("tail", t)] => do
    match ← p h with
    | .bool false => some false
    | .bool true => allCells p t
    | _ => none
  | .obj (some "cons") _ => none
  | _ => some true

/-- `listAny`'s loop over a chain: `true` at the first head `p` is `true` of. -/
def anyCells (p : TVal → Option TVal) : TVal → Option Bool
  | .obj (some "cons") [("head", h), ("tail", t)] => do
    match ← p h with
    | .bool true => some true
    | .bool false => anyCells p t
    | _ => none
  | .obj (some "cons") _ => none
  | _ => some false

/-- `listFind`'s loop over a chain: the first head `p` is `true` of, as a tagged option. -/
def findCells (p : TVal → Option TVal) : TVal → Option TVal
  | .obj (some "cons") [("head", h), ("tail", t)] => do
    match ← p h with
    | .bool true => some (.obj (some "some") [("val", h)])
    | .bool false => findCells p t
    | _ => none
  | .obj (some "cons") _ => none
  | _ => some (.obj (some "none") [])

/-- `Array.prototype.filter` with `p` (ECMA-262): the elements `p` is `true` of, in order. -/
def filterL (p : TVal → Option TVal) : List TVal → Option (List TVal)
  | [] => some []
  | x :: xs => do
    match ← p x with
    | .bool true => do some (x :: (← filterL p xs))
    | .bool false => filterL p xs
    | _ => none

/-- `listFilterMap`'s loop: the `val` of each tagged `some` `f` gives, in order. -/
def filterMapL (f : TVal → Option TVal) : List TVal → Option (List TVal)
  | [] => some []
  | x :: xs => do
    match ← f x with
    | .obj (some "some") [("val", v)] => do some (v :: (← filterMapL f xs))
    | .obj (some "none") [] => filterMapL f xs
    | _ => none

/-- `listAll(xs, p)`; the array branch is not modelled (a fault). -/
def listAllT (p : TVal → Option TVal) : TVal → Option TVal
  | .arr _ => none
  | xs => (allCells p xs).map .bool

/-- `listAny(xs, p)`. -/
def listAnyT (p : TVal → Option TVal) : TVal → Option TVal
  | .arr _ => none
  | xs => (anyCells p xs).map .bool

/-- `listFind(p, xs)`. -/
def listFindT (p : TVal → Option TVal) : TVal → Option TVal
  | .arr _ => none
  | xs => findCells p xs

/-- `listFilter(p, xs)`: `elems` of a chain is `arrayOfList` (the heads, `mapCells some`), then
`filter`, then `sameKind` of a chain is `listOfArray` (`chainOf`). -/
def listFilterT (p : TVal → Option TVal) : TVal → Option TVal
  | .arr _ => none
  | xs => do some (chainOf (← filterL p (← mapCells some xs)))

/-- `listFilterMap(f, xs)`. -/
def listFilterMapT (f : TVal → Option TVal) : TVal → Option TVal
  | .arr _ => none
  | xs => do some (chainOf (← filterMapL f (← mapCells some xs)))

/-- `optionMapT(f, o)`. -/
def optionMapTT (f : TVal → Option TVal) : TVal → Option TVal
  | .obj (some "none") [] => some (.obj (some "none") [])
  | .obj (some "some") [("val", v)] => do some (.obj (some "some") [("val", ← f v)])
  | _ => none

/-- The name an arrow's parameter is written with: `_n` for one its body does not read. -/
def paramName (n : String) (used : Bool) : String := if used then n else "_" ++ n

/-- `env` with the first binding of `n` replaced by `v`; `none` if `n` is unbound. -/
def setVar (env : Env) (n : String) (v : TVal) : Option Env :=
  if env.any (·.1 == n) then
    some (go env)
  else none
where
  go : Env → Env
    | [] => []
    | (k, w) :: rest => if k == n then (k, v) :: rest else (k, w) :: go rest

/-- The bodies a `default` adds to the end of a `switch`: the error arm is a
`return rt.badTag(..)`, which throws. -/
def dfltBodies : TDefault → List (List TStmt)
  | .none => []
  | .blk b => [b]
  | .bad ty x => [[.ret (.rt "badTag" [.str ty, x])]]

/-- The first `case` whose label is `s` and everything from it on. -/
def fromCase (s : String) : List (String × List TStmt) → Option (List (String × List TStmt))
  | [] => none
  | c :: cs => if c.1 == s then some (c :: cs) else fromCase s cs

mutual
/-- The value of an expression. -/
def evalE (tp : TProg) : Nat → Env → TExpr → Option TVal
  | 0, _, _ => none
  | d + 1, env, e =>
    match e with
    | .id n => env.lookup n
    | .big n => some (.big n)
    | .num n => some (.num n)
    | .str s => some (.str s)
    | .bool b => some (.bool b)
    | .undef => some .undef
    | .null => some .null
    | .paren e => evalE tp d env e
    | .cast e _ => evalE tp d env e
    | .asConst e => evalE tp d env e
    | .bin .and a b => do
      match ← evalE tp d env a with
      | .bool false => some (.bool false)
      | .bool true =>
        match ← evalE tp d env b with
        | .bool y => some (.bool y)
        | _ => none
      | _ => none
    | .bin .or a b => do
      match ← evalE tp d env a with
      | .bool true => some (.bool true)
      | .bool false =>
        match ← evalE tp d env b with
        | .bool y => some (.bool y)
        | _ => none
      | _ => none
    | .bin op a b => do
      let x ← evalE tp d env a
      let y ← evalE tp d env b
      binOp op x y
    | .un op a => do unOp op (← evalE tp d env a)
    | .call f args => do
      let vs ← evalEs tp d env args
      callF tp d f vs
    | .rt f args => do rtCall f (← evalEs tp d env args)
    | .member e f => do memberOf (← evalE tp d env e) (Leanto.Backend.Common.fieldId f)
    | .prop e f => do propOf (← evalE tp d env e) f
    | .method e m args => do
      let r ← evalE tp d env e
      methodOf r m (← evalEs tp d env args)
    -- an array read at `Number(i)` of a `bigint` (`numIndexOf`)
    | .index e i =>
      match i with
      | .gcall "Number" [j] => do numIndexOf (← evalE tp d env e) (← evalE tp d env j)
      | i => do indexOf (← evalE tp d env e) (← evalE tp d env i)
    | .arr items => do some (.arr (← evalEs tp d env items))
    | .obj tag props => do some (.obj tag (← evalProps tp d env props))
    | .kv1 k e => do some (.obj none [(k, ← evalE tp d env e)])
    | .inn k e => do inV k (← evalE tp d env e)
    | .tagOf e => do tagOfV (← evalE tp d env e)
    | .bigintOf e => do
      match ← evalE tp d env e with
      | .num n => some (.big n)
      | _ => none
    | .opq op args _ => do hostOf op (← evalEs tp d env args)
    | .gcall f args => do gcallOf f (← evalEs tp d env args)
    -- an arrow written in place as the function of `listMap`, `listFoldl`: its body runs in
    -- the environment of the call with the parameters bound first
    | .hof "listMap" [(x, _)] [u] _ body [xs] => do
      listMapT (fun h => evalE tp d ((paramName x u, h) :: env) body) (← evalE tp d env xs)
    | .hof "listFoldl" [(a, _), (x, _)] [ua, ux] _ body [init, xs] => do
      let i ← evalE tp d env init
      let c ← evalE tp d env xs
      -- (two parameters of one name are a SyntaxError, ECMA-262 arrow parameters)
      if paramName a ua == paramName x ux then none else
      listFoldlT (fun acc h => evalE tp d ((paramName x ux, h) :: (paramName a ua, acc) :: env) body) i c
    | .hof "listAll" [(x, _)] [u] _ body [xs] => do
      listAllT (fun h => evalE tp d ((paramName x u, h) :: env) body) (← evalE tp d env xs)
    | .hof "listAny" [(x, _)] [u] _ body [xs] => do
      listAnyT (fun h => evalE tp d ((paramName x u, h) :: env) body) (← evalE tp d env xs)
    | .hof "listFind" [(x, _)] [u] _ body [xs] => do
      listFindT (fun h => evalE tp d ((paramName x u, h) :: env) body) (← evalE tp d env xs)
    | .hof "listFilter" [(x, _)] [u] _ body [xs] => do
      listFilterT (fun h => evalE tp d ((paramName x u, h) :: env) body) (← evalE tp d env xs)
    | .hof "listFilterMap" [(x, _)] [u] _ body [xs] => do
      listFilterMapT (fun h => evalE tp d ((paramName x u, h) :: env) body) (← evalE tp d env xs)
    | .hof "optionMapT" [(x, _)] [u] _ body [o] => do
      optionMapTT (fun h => evalE tp d ((paramName x u, h) :: env) body) (← evalE tp d env o)
    | .hof .. => none
    -- model: TypeScript's non-null assertion `e!` is erased when compiled (it checks types
    -- only): its value is `e`'s
    | .nonnull e => evalE tp d env e
    -- function values (and the forms only the unchecked part of a tree uses: a
    -- conditional, a key helper) are not modelled yet: no value
    | .spread _ | .lam .. | .lamB .. | .app .. | .cond .. | .keyFn _ => none

/-- The values of a list of expressions, in order. -/
def evalEs (tp : TProg) : Nat → Env → List TExpr → Option (List TVal)
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | d + 1, env, e :: es => do
    let v ← evalE tp d env e
    let vs ← evalEs tp d env es
    some (v :: vs)

/-- The properties of an object literal, in order. -/
def evalProps (tp : TProg) : Nat → Env → List (String × TExpr) → Option (List (String × TVal))
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | d + 1, env, (n, e) :: ps => do
    let v ← evalE tp d env e
    let vs ← evalProps tp d env ps
    some ((Leanto.Backend.Common.fieldId n, v) :: vs)

/-- A call of a function of the program: a body that falls off its end returns
`undefined`. -/
def callF (tp : TProg) : Nat → Name → List TVal → Option TVal
  | 0, _, _ => none
  | d + 1, f, args =>
    match tp.fns[f]? with
    | none => none
    | some tf =>
      let ps := tf.decl.params.map (·.1)
      if ps.length != args.length then none
      else
        do
          match ← execBlock tp d (ps.zip args) tf.body with
          | .ret v => some v
          | .next _ => some .undef
          | _ => none

/-- Run a block whose bindings end with it (`outer` is the scope it starts in). -/
def scopedB (tp : TProg) : Nat → Env → Env → List TStmt → Option Flow
  | 0, _, _, _ => none
  | d + 1, outer, inner, b =>
    do
      match ← execBlock tp d inner b with
      | .next e => some (.next (e.drop (e.length - outer.length)))
      | .cont e => some (.cont (e.drop (e.length - outer.length)))
      | .brk e => some (.brk (e.drop (e.length - outer.length)))
      | .ret v => some (.ret v)

/-- Run statements in order, stopping at the first that does not fall through. -/
def execBlock (tp : TProg) : Nat → Env → List TStmt → Option Flow
  | _, env, [] => some (.next env)
  | 0, _, _ :: _ => none
  | d + 1, env, s :: rest =>
    do
      match ← execStmt tp d env s with
      | .next env' => execBlock tp d env' rest
      | fl => some fl

def execStmt (tp : TProg) : Nat → Env → TStmt → Option Flow
  | 0, _, _ => none
  | d + 1, env, st =>
    match st with
    | .const n _ _ e => do some (.next ((n, ← evalE tp d env e) :: env))
    | .letD n _ => some (.next ((n, .undef) :: env))
    | .letI n _ e => do some (.next ((n, ← evalE tp d env e) :: env))
    | .assign n e => do
      let v ← evalE tp d env e
      some (.next (← setVar env n v))
    | .assignMany ns es => do
      let vs ← evalEs tp d env es
      if ns.length != vs.length then none
      else
        let env' ← (ns.zip vs).foldlM (fun env (n, v) => setVar env n v) env
        some (.next env')
    | .ret e => do some (.ret (← evalE tp d env e))
    | .cont => some (.cont env)
    | .brk => some (.brk env)
    | .loop body => runLoop tp d env body
    | .ifS c t e => do
      match ← evalE tp d env c with
      | .bool true => scopedB tp d env env t
      | .bool false => execElse tp d env e
      | _ => none
    | .switch disc cases dflt => do
      match ← evalE tp d env disc with
      | .str s =>
        let bodies := match fromCase s cases with
          | some cs => cs.map (·.2) ++ dfltBodies dflt
          | none => dfltBodies dflt
        match ← runCases tp d env bodies with
        | .brk e => some (.next e)
        | fl => some fl
      | _ => none

/-- The `else` of an `if` whose condition was false. -/
def execElse (tp : TProg) : Nat → Env → TElse → Option Flow
  | 0, _, _ => none
  | _ + 1, env, .none => some (.next env)
  | d + 1, env, .blk b => scopedB tp d env env b
  | d + 1, env, .elif c t e => do
    match ← evalE tp d env c with
    | .bool true => scopedB tp d env env t
    | .bool false => execElse tp d env e
    | _ => none

/-- The bodies of a `switch` from the matching case on: one that does not end the
statement (`next`) runs into the next, as in ECMAScript. -/
def runCases (tp : TProg) : Nat → Env → List (List TStmt) → Option Flow
  | 0, _, _ => none
  | _ + 1, env, [] => some (.next env)
  | d + 1, env, b :: bs =>
    do
      match ← scopedB tp d env env b with
      | .next e => runCases tp d e bs
      | fl => some fl

/-- `while (true) { body }`: each pass starts from the environment the last left. -/
def runLoop (tp : TProg) : Nat → Env → List TStmt → Option Flow
  | 0, _, _ => none
  | d + 1, outer, body =>
    do
      match ← scopedB tp d outer outer body with
      | .ret v => some (.ret v)
      | .next e | .cont e => runLoop tp d e body
      | .brk e => some (.next e)
end

/-- The value of the call `f args` of the program, with budget `d`. -/
def tsCall (tp : TProg) (d : Nat) (f : Name) (args : List TVal) : Option TVal :=
  callF tp d f args

end Correctness.Target.TS
