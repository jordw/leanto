import Leanto.IR

/-!
# The TypeScript subset leanto emits for function bodies: its syntax tree

`proposals/proofs-0.8.md`, link 3 (the IR becomes a TypeScript program). A
function body goes IR → this tree (`Leanto.Backend.TS.block`, in `TS.lean`) → text
(`Leanto.Backend.TS.pBlock`, which only concatenates): the only way a body is
written. `TSCheck.chkFn` accepts the tree of a function or not, and the proofs in
`Correctness/Target/TS/` are about what it accepts. `tests/target-ts/` parses the printed text with the
real TypeScript parser and checks that it is this tree again, so the printer is
not trusted.

The tree is exactly what the printer writes, parentheses included (`paren`):
the translator puts them by its precedence table, and the round trip catches a
missing one.
Type annotations (`Ty`) are carried for the printer and mean nothing to the
semantics (TypeScript erases them).

Names: a call names the Lean function (`Name`), which the printer turns into
the identifier it imports or declares; a member names the IR field, which the
printer turns into a property (`fieldId`). The tree itself never mentions the
printed spelling, so the semantics (`Correctness/Target/TS/Sem.lean`) and the
proof need not know it.
-/

namespace Leanto.Backend.TS.Ast

open Lean (Name)
open Leanto.IR

/-- The binary operators of the subset (printed with the precedence of
`binOps` in the printer: `*` 12, `+ -` 11, `< <=` 9, `=== !==` 8, `&&` 4, `||` 3). -/
inductive BinOp where
  | add | sub | mul
  | eqq | neq
  | lt | le
  | and | or
  /-- `??`. -/
  | nullish
  /-- `>=`. -/
  | ge
  /-- `&`, `|`, `^`, `<<`, `>>`, `**`, `%`. -/
  | band | bor | bxor | shl | shr | pow | rem
  deriving BEq, DecidableEq, Repr, Inhabited

inductive UnOp where
  | not
  | neg
  /-- `~`. -/
  | bnot
  deriving BEq, Repr, Inhabited

mutual
/-- An expression. -/
inductive TExpr where
  | id (n : String)
  /-- A `bigint` literal, `5n`. -/
  | big (n : Nat)
  /-- A `number` literal, `0`. -/
  | num (n : Nat)
  | str (s : String)
  | bool (b : Bool)
  | undef
  | null
  | paren (e : TExpr)
  | bin (op : BinOp) (a b : TExpr)
  | un (op : UnOp) (a : TExpr)
  /-- A call of a function of the program. -/
  | call (f : Name) (args : List TExpr)
  /-- A call of a runtime function, `rt.f(args)`. -/
  | rt (f : String) (args : List TExpr)
  /-- `e.prop`: the property of the IR field `prop`. -/
  | member (e : TExpr) (prop : String)
  /-- `e.length`, `e.slice(1)`, ...: a built-in property or method of an array. -/
  | prop (e : TExpr) (name : String)
  | method (e : TExpr) (name : String) (args : List TExpr)
  /-- `e[i]`. -/
  | index (e : TExpr) (i : TExpr)
  /-- `[a, b]`. -/
  | arr (items : List TExpr)
  /-- `e as T` (erased). -/
  | cast (e : TExpr) (t : Ty)
  /-- `e as const` (erased). -/
  | asConst (e : TExpr)
  /-- `{ tag: "c", f: e, ... }`: a tag, then properties by IR field name
  (`f` alone where `e` is the variable `f`). -/
  | obj (tag : Option String) (props : List (String × TExpr))
  /-- `{ k: e }`, always written out (`Except`'s `ok` and `error`). -/
  | kv1 (k : String) (e : TExpr)
  /-- `"k" in e`. -/
  | inn (k : String) (e : TExpr)
  /-- `e.tag`: the tag of a union value. -/
  | tagOf (e : TExpr)
  /-- `BigInt(e)`: a `number` as a `bigint`. -/
  | bigintOf (e : TExpr)
  /-- A primitive written as `form` (a tree of the TypeScript the printer writes, which
  contains the trees `args`): what it computes is what the IR primitive `op` computes on
  the values of `args`, by the model `Correctness/Target/TS/Host.lean`, which `tests/target-ts`
  checks against node. The proof does not look inside `form`; the parse-back test does. -/
  | opq (op : IR.Prim) (args : List TExpr) (form : TExpr)
  /-- `f(args)` for a global function of the host (`String(x)`). -/
  | gcall (f : String) (args : List TExpr)
  /-- `...e`, in an array literal. -/
  | spread (e : TExpr)
  /-- `e!`, the non-null assertion (erased). -/
  | nonnull (e : TExpr)
  /-- `(a: T, _b: U): R => body`: an arrow function with an expression body. `used` says,
  per parameter, whether the body reads it (one it does not is written `_b`). -/
  | lam (ps : List (String × Ty)) (used : List Bool) (ret : Ty) (body : TExpr)
  /-- `f(args)` for a function value `f`. -/
  | app (f : TExpr) (args : List TExpr)
  /-- `(a: T, _b: U): R => { body }`: an arrow function with a block body. -/
  | lamB (ps : List (String × Ty)) (used : List Bool) (ret : Ty) (body : List TStmt)
  /-- `rt.f((a: T, ...): R => body, args)`: a runtime function whose function operand is an
  arrow function with an expression body written in place (`hofFirst`: the first operand;
  `hofLast`: the last); the text is that of `rt f (hofArgs f (lam ps used ret body) args)`. The tree evaluator runs `body` for each
  element in the environment of the call (`Correctness/Target/TS/Sem.lean`), with no
  function value. -/
  | hof (f : String) (ps : List (String × Ty)) (used : List Bool) (ret : Ty) (body : TExpr)
      (args : List TExpr)
  /-- `c ? a : b`. -/
  | cond (c a b : TExpr)
  /-- The `KeyFn` the map operations take for keys of type `t` (a helper of the module,
  `$key_T`): an identifier the printer resolves. -/
  | keyFn (t : Ty)

/-- The `else` of an `if`. -/
inductive TElse where
  | none
  | blk (b : List TStmt)
  | elif (c : TExpr) (t : List TStmt) (e : TElse)

/-- The `default` of a `switch`. -/
inductive TDefault where
  /-- None written. -/
  | none
  /-- `default: { body }`. -/
  | blk (b : List TStmt)
  /-- `default: return rt.badTag("T", x);`: a tag no constructor has. -/
  | bad (ty : String) (x : TExpr)

/-- A statement. -/
inductive TStmt where
  /-- `const n: annot = e;`. `used` false: the binding of a field nothing
  reads, which the printer leaves out. -/
  | const (n : String) (used : Bool) (annot : Option Ty) (e : TExpr)
  /-- `let n: T;` -/
  | letD (n : String) (t : Ty)
  /-- `let n: T = e;` -/
  | letI (n : String) (t : Ty) (e : TExpr)
  /-- `n = e;` -/
  | assign (n : String) (e : TExpr)
  /-- `[a, b] = [e, f];` -/
  | assignMany (ns : List String) (es : List TExpr)
  | ret (e : TExpr)
  | cont
  | brk
  /-- `while (true) { body }` -/
  | loop (body : List TStmt)
  | ifS (c : TExpr) (t : List TStmt) (e : TElse)
  /-- `switch (d) { case "k": { body } ... default ... }`: a case ends in `brk`
  unless its body does not fall through. -/
  | switch (d : TExpr) (cases : List (String × List TStmt)) (dflt : TDefault)
end

instance : Inhabited TExpr := ⟨.undef⟩
instance : Inhabited TStmt := ⟨.cont⟩

/-- A translated function: the declaration it came from (its signature is
printed from it) and the statements of its body. -/
structure TFn where
  decl : FnDecl
  /-- The parameters the body reads (the others are printed `_`-prefixed). -/
  used : List String
  body : List TStmt

/-- The runtime functions whose first operand is the arrow of a `hof` node. -/
def hofFirst : List String := ["listMap", "listFoldl", "listFilter", "listFilterMap", "listFind", "optionMapT"]

/-- The runtime functions whose last operand is the arrow of a `hof` node. -/
def hofLast : List String := ["listAll", "listAny"]

/-- The operands of a `hof` node's call, the arrow `lam` in its place. -/
def hofArgs (f : String) (lam : TExpr) (args : List TExpr) : List TExpr :=
  if hofLast.contains f then args ++ [lam] else lam :: args

end Leanto.Backend.TS.Ast
