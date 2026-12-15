import Leanto.IR
import Leanto.Backend.TSAst
import Leanto.Backend.Common

/-!
# IR → the TypeScript syntax tree (proofs-0.8, link 3)

`lowerFn` turns a Core IR function into a tree of `TSAst.lean` for the subset
the per-construct proofs cover (`Correctness/Target/TS/Sim.lean`), and `none` for
anything else. The backend does not call it (it builds every tree with
`TS.block` and checks it with `TSCheck.chkFn`); `primTpl`, `binOps` and the
templates below are shared with the backend, which writes the primitives as the
checker reads them. The recursion is structural, so the proof unfolds it.

It makes every decision the printer needs, by these rules: the parentheses (`wrap`, with the precedence
`exprP` gave), the type annotations of a `const` (`annotFor`), the bindings of
a `switch` arm, the shape of an `if` chain (`lowerIf`), `break;` after an arm
that does not end the case (`terminates`). The semantics ignores annotations
and `used` flags; the printer prints from them.

What the translator checks beyond the shape (each is a premise of the proof,
or a condition under which the model of TypeScript is faithful):
* `Ty.safe` types for parameters, results and locals: no `uintN`/`sintN`, whose
  IR values carry a width the host value (a `bigint`) does not;
* every local of the function is bound once (no shadowing: a `const` is never
  bound twice in a block), the names that are assigned are `let`s and the rest
  `const`s;
* a `match` is on a variable, over an enum or a union of the program whose JSON
  tags are all different.
-/

namespace Leanto.Backend.TS.Lower

open Lean (Name)
open Leanto.IR
open Leanto.Backend.TS.Ast

/-- The string an enum value or a union's `tag` is in TypeScript: the
constructor's JSON string, Lean's name (`mk'`), as the codecs write it. -/
def ctorStr (d : TypeDecl) (c : String) : String :=
  match d with
  | .enum _ cs ts => enumTag cs ts c
  | .union _ _ cs => ((cs.find? (·.name == c)).map (·.jsonTag)).getD c
  | .struct .. => c

/-- The constructor names of an enum or a union. -/
def ctorNames : TypeDecl → List String
  | .enum _ cs _ => cs
  | .union _ _ cs => cs.map (·.name)
  | .struct .. => []

/-- The JSON tags of the constructors are pairwise different (a tag finds its
constructor). -/
def tagsDistinct (d : TypeDecl) : Bool :=
  let ts := (ctorNames d).map (ctorStr d)
  ts.eraseDups.length == ts.length

/-- What the translator knows of the program and the function. -/
structure Cx where
  types : Std.HashMap Name TypeDecl
  /-- The names bound by `var_` and `declare` anywhere in the function. -/
  muts : List String

/-- A type whose IR values are the host's: the fixed widths are not. -/
def Ty.safe : Ty → Bool
  | .uint _ | .sint _ | .strBuf | .float | .fn .. => false
  -- a list is a chain of cons cells and an array a JavaScript array: a binding at either
  -- needs the kind of its value (the checker's kinds, `TSCheck.lean`)
  | .list _ | .array _ => false
  | _ => true

/-- Parenthesize `e`, of precedence `p`, where `min` is needed. -/
def wrap (p min : Nat) (e : TExpr) : TExpr := if p < min then .paren e else e

/-- `wrap` on a lowered expression. -/
def wrapP (r : TExpr × Nat) (min : Nat) : TExpr := wrap r.2 min r.1

/-- The printer's `binOps` for the primitives this subset has: (primitive,
operator, precedence). -/
def binOps : List (IR.Prim × BinOp × Nat) := [
  (.nat_add, .add, 11), (.nat_mul, .mul, 12), (.string_append, .add, 11),
  (.nat_eq, .eqq, 8), (.string_eq, .eqq, 8), (.bool_eq, .eqq, 8),
  (.nat_lt, .lt, 9), (.nat_le, .le, 9),
  (.int_add, .add, 11), (.int_sub, .sub, 11), (.int_mul, .mul, 12),
  (.int_eq, .eqq, 8), (.int_lt, .lt, 9), (.int_le, .le, 9),
  (.bool_and, .and, 4), (.bool_or, .or, 3), (.char_eq, .eqq, 8)]

/-- Primitives that are one call of a runtime function: (primitive, function,
arity). -/
def rtPrims : List (IR.Prim × String × Nat) := [
  (.nat_sub, "natSub", 2), (.nat_div, "natDiv", 2), (.nat_mod, "natMod", 2),
  (.int_div, "intDiv", 2), (.int_mod, "intMod", 2),
  (.int_to_nat, "intToNat", 1), (.int_nat_abs, "intNatAbs", 1)]

/-- Does the text of the tree start with `-`? (A negation, whose operand the printer
parenthesizes: `-(-x)`.) -/
def startsNeg : TExpr → Bool
  | .un .neg _ => true
  | .opq _ _ f => startsNeg f
  | _ => false

/-- A char literal below the surrogates, which compares the same as UTF-16. -/
def bmpTree : TExpr → Bool
  | .str s => match s.toList with
    | [c] => c.toNat < 0xD800
    | _ => false
  | _ => false

/-- The primitives written as an `opq` node: the node holds the operands as the printer
prints them (`args`) and the TypeScript written (`form`), which contains them. Context-free
spellings only: what is written depends on the operands' text and precedence, not on how
they were built. -/
def opqTpl (op : IR.Prim) (rs : List (TExpr × Nat)) : Option (TExpr × Nat) :=
  let mk (args : List TExpr) (form : TExpr) (p : Nat) : Option (TExpr × Nat) :=
    some (.opq op args form, p)
  let rt1 (f : String) : Option (TExpr × Nat) :=
    let xs := rs.map (wrapP · 1)
    mk xs (.rt f xs) 19
  match op, rs with
  | .nat_repr, [a] | .int_repr, [a] => let x := wrapP a 1; mk [x] (.gcall "String" [x]) 19
  | .panic_unless, [_, _, _] => rt1 "panicUnless"
  | .string_length, [_] => rt1 "strLength"
  | .char_to_nat, [c] =>
    let x := wrapP c 19
    mk [x] (.bigintOf (.nonnull (.method x "codePointAt" [.num 0]))) 19
  | .char_of_nat, [_] => rt1 "charOfNat"
  | .int_neg, [a] =>
    let x := wrapP a 15
    let x := if startsNeg x then .paren x else x
    mk [x] (.un .neg x) 15
  | .string_utf8_size, [_] => rt1 "strUtf8Size"
  | .string_get, [_, _] => rt1 "strGet"
  | .string_is_valid, [_, _] => rt1 "strIsValid"
  | .string_prev, [_, _] => rt1 "strPrev"
  | .string_extract, [_, _, _] => rt1 "strExtract"
  | .string_push, [s, c] =>
    let x := wrapP s 11
    let y := wrapP c 12
    mk [x, y] (.bin .add x y) 11
  | .string_singleton, [c] => mk [c.1] c.1 c.2
  | .string_to_list, [_] => rt1 "stringToList"
  | .string_of_list, [_] => rt1 "stringOfList"
  | .char_lt, [a, b] | .char_le, [a, b] =>
    if bmpTree a.1 || bmpTree b.1 then
      let x := wrapP a 9
      let y := wrapP b 10
      mk [x, y] (.bin (if op == .char_lt then .lt else .le) x y) 9
    else rt1 (if op == .char_lt then "charLt" else "charLe")
  | .nat_max, [_, _] => rt1 "max"
  | .nat_min, [_, _] => rt1 "min"
  | .string_lt, [_, _] => rt1 "stringLt"
  | .string_contains, [_, _] => rt1 "strContains"
  | .string_split_on, [_, _] => rt1 "stringSplitOn"
  -- sequences: the runtime's functions dispatch on an array and a chain of cons cells, as
  -- the IR's `seqOf` does, and give a sequence of the same kind (runtime.ts, "Lists and
  -- options"); a literal is written as one
  | .list_reverse, [_] => rt1 "listReverse"
  -- `[a, b]` onto an array literal, `rt.listOfArray([a, b])` onto `rt.nil()` or onto such a
  -- literal, else `rt.cons(h, t)`
  | .list_cons, [h, t] =>
    let x := wrapP h 1
    let y := wrapP t 19
    match t.1 with
    | .arr is | .opq _ _ (.arr is) => mk [x, y] (.arr (x :: is)) 20
    | .rt "nil" [] => mk [x, y] (.rt "listOfArray" [.arr [x]]) 19
    | .opq .list_cons _ (.rt "listOfArray" [.arr is]) => mk [x, y] (.rt "listOfArray" [.arr (x :: is)]) 19
    | _ => mk [x, y] (.rt "cons" [x, y]) 19
  -- `[a, b]` for pushes onto an array literal, else `rt.seqPush(xs, x)`
  | .array_push, [a, v] =>
    let y := wrapP v 1
    let x := wrapP a 19
    match a.1 with
    | .arr is | .opq _ _ (.arr is) => mk [x, y] (.arr (is ++ [y])) 20
    | _ => mk [x, y] (.rt "seqPush" [wrapP a 1, y]) 19
  | .list_append, [_, _] => rt1 "listAppend"
  | .array_set, [_, _, _] => rt1 "seqSet"
  | .array_get_d, [_, _, _] => rt1 "seqGetD"
  | .list_head_d, [_, _] => rt1 "listHeadD"
  | .list_length, [_] | .array_size, [_] => rt1 "listLength"
  -- `List.toArray`, `Array.toList`, `Array.mk` (`seqKinds`): a literal is written as the
  -- literal of the other kind
  | .array_to_list, [l] =>
    let x := wrapP l 19
    match l.1 with
    | .rt "nil" [] => mk [x] (.arr []) 20
    | .opq .list_cons _ (.rt "listOfArray" [.arr is]) => mk [x] (.arr is) 20
    | .arr is | .opq _ _ (.arr is) => mk [x] (.rt "listOfArray" [.arr is]) 19
    | _ => mk [x] (.rt "arrayToList" [wrapP l 1]) 19
  | .list_is_empty, [_] => rt1 "listIsEmpty"
  -- the primitives that give a `List` give a chain of cons cells
  | .list_replicate, [_, _] => rt1 "listReplicate"
  | .list_range, [_] => rt1 "listRange"
  | .string_intercalate, [_, _] => rt1 "stringIntercalate"
  -- options are the Core IR's: `{ tag: "none" }` and `{ tag: "some", val }` (runtime.ts,
  -- "Lists and options"), at every type
  | .option_none, [] => mk [] (.rt "none" []) 19
  | .option_some, [_] => rt1 "some"
  | .option_get_d, [_, _] => rt1 "optionGetD"
  | .option_is_some, [o] | .option_is_none, [o] =>
    let x := wrapP o 19
    mk [x] (.bin .eqq (.tagOf x) (.str (if op == .option_is_some then "some" else "none"))) 8
  | _, _ => none

/-- `uint<bits>_<op>`: the printer's `uintPrim` for the operations of the subset. -/
def uintTpl (bits : Nat) (op : String) (rs : List (TExpr × Nat)) : Option (TExpr × Nat) :=
  let wrapU (e : TExpr) : TExpr := .gcall "BigInt.asUintN" [.num bits, e]
  let bin (o : BinOp) (p : Nat) : Option TExpr := match rs with
    | [a, b] => some (.bin o (wrapP a p) (wrapP b (p + 1)))
    | _ => none
  match op, rs with
  | "add", _ => (bin .add 11).map (wrapU ·, 19)
  | "sub", _ => (bin .sub 11).map (wrapU ·, 19)
  | "mul", _ => (bin .mul 12).map (wrapU ·, 19)
  | "div", [a, b] => some (.rt "natDiv" [wrapP a 1, wrapP b 1], 19)
  | "mod", [a, b] => some (.rt "natMod" [wrapP a 1, wrapP b 1], 19)
  | "eq", _ => (bin .eqq 8).map (·, 8)
  | "lt", _ => (bin .lt 9).map (·, 9)
  | "le", _ => (bin .le 9).map (·, 9)
  | "to_nat", [a] => some a
  | "of_nat", [a] => some (wrapU (wrapP a 1), 19)
  | _, _ => none

/-- `sint<bits>_<op>` as the printer's `sintPrim` writes it (the subset: arithmetic,
`div`/`mod` through `rt.sintDiv`/`sintMod`, comparisons, conversions). -/
def sintTpl (bits : Nat) (op : String) (rs : List (TExpr × Nat)) : Option (TExpr × Nat) :=
  let wrapS (e : TExpr) : TExpr := .gcall "BigInt.asIntN" [.num bits, e]
  let bin (o : BinOp) : Option TExpr := match rs with
    | [a, b] => some (.bin o (wrapP a 11) (wrapP b 12))
    | _ => none
  match op, rs with
  | "add", _ => (bin .add).map (wrapS ·, 19)
  | "sub", _ => (bin .sub).map (wrapS ·, 19)
  | "mul", _ => (bin .mul).map (wrapS ·, 19)
  | "div", [a, b] => some (wrapS (.rt "sintDiv" [wrapP a 1, wrapP b 1]), 19)
  | "mod", [a, b] => some (wrapS (.rt "sintMod" [wrapP a 1, wrapP b 1]), 19)
  | "eq", _ => (bin .eqq).map (·, 8)
  | "lt", _ => (bin .lt).map (·, 9)
  | "le", _ => (bin .le).map (·, 9)
  | "to_nat", [a] => some (.rt "sintToNat" [wrapP a 1], 19)
  | "to_int", [a] => some a
  | "of_nat", [a] | "of_int", [a] => some (wrapS (wrapP a 1), 19)
  | "to_sint8", [a] => some (.gcall "BigInt.asIntN" [.num 8, wrapP a 1], 19)
  | "to_sint16", [a] => some (.gcall "BigInt.asIntN" [.num 16, wrapP a 1], 19)
  | "to_sint32", [a] => some (.gcall "BigInt.asIntN" [.num 32, wrapP a 1], 19)
  | "to_sint64", [a] => some (.gcall "BigInt.asIntN" [.num 64, wrapP a 1], 19)
  | _, _ => none

/-- The primitive `op` on operands already lowered (each with its precedence):
the printer's `prim` for the primitives of the subset. -/
def primTpl (op : IR.Prim) (rs : List (TExpr × Nat)) : Option (TExpr × Nat) :=
  match op with
  | .uint bits o => uintTpl bits o rs
  | .sint bits o => sintTpl bits o rs
  | _ =>
  match binOps.find? (·.1 == op) with
  | some (_, o, p) =>
    match rs with
    | [a, b] => some (.bin o (wrapP a p) (wrapP b (p + 1)), p)
    | _ => none
  | none =>
  match rtPrims.find? (·.1 == op) with
  | some (_, f, n) =>
    if rs.length == n then some (.rt f (rs.map (wrapP · 1)), 19) else none
  | none =>
  match op, rs with
  | .bool_not, [a] => some (.un .not (wrapP a 15), 15)
  | .int_of_nat, [a] => some a
  | .list_nil, [] => some (.rt "nil" [], 19)
  | .array_empty, [] => some (.arr [], 20)
  | .prod_mk, [a, b] => some (.asConst (.arr [wrapP a 1, wrapP b 1]), 2)
  | .prod_fst, [p] => some (.index (wrapP p 19) (.num 0), 19)
  | .prod_snd, [p] => some (.index (wrapP p 19) (.num 1), 19)
  | .except_ok, [x] => some (.kv1 "ok" (wrapP x 1), 20)
  | .except_error, [x] => some (.kv1 "error" (wrapP x 1), 20)
  | _, _ => opqTpl op rs

mutual
/-- Does control never fall off the end of this statement? (A `loop` leaves only by a
`return`.) Structural, so the proofs can unfold it. -/
def terminatesS : Stmt → Bool
  | .return_ _ | .continue_ | .unreachable_ => true
  | .loop _ => true
  | .if_ _ t e => terminates t && terminates e
  | .match_ _ _ arms d => terminatesArms arms && (match d with | some b => terminates b | none => true)
  | _ => false

/-- Does control never fall off the end of `b`? -/
def terminates : List Stmt → Bool
  | [] => false
  | [s] => terminatesS s
  | _ :: rest => terminates rest

def terminatesArms : List Arm → Bool
  | [] => true
  | .mk _ _ b :: arms => terminates b && terminatesArms arms
end

/-- Whether `t` contains an enum type (a union of string literals, which
tsc widens to `string` in an unannotated array or object). -/
partial def mentionsEnum (types : Std.HashMap Name TypeDecl) : Ty → Bool
  | .named n as => (match types.get? n with | some (.enum ..) => true | _ => false) || as.any (mentionsEnum types)
  | .list t | .array t | .option t => mentionsEnum types t
  | .except a b | .prod a b | .map a b | .tmap a b => mentionsEnum types a || mentionsEnum types b
  | _ => false

/-- Does `t` mention a type declared in the program (a structure, union or
enum)? -/
partial def mentionsUserType (types : Std.HashMap Name TypeDecl) : Ty → Bool
  | .named n as => types.contains n || as.any (mentionsUserType types)
  | .list t | .array t | .option t => mentionsUserType types t
  | .except a b | .prod a b | .map a b | .tmap a b => mentionsUserType types a || mentionsUserType types b
  | _ => false

/-- Does `e` build an object literal (a constructor) outside any lambda? -/
partial def hasConstruct : IR.Expr → Bool
  | .construct .. => true
  | .call _ as | .prim _ as => as.any hasConstruct
  | .apply f as => hasConstruct f || as.any hasConstruct
  | .field e _ => hasConstruct e
  | _ => false

partial def needsAnnot : IR.Expr → Bool
  | .prim .list_at _ | .prim .list_nil _ | .prim .array_empty _ | .prim .map_empty _ | .prim (IR.Prim.tmap .empty) _ | .prim .option_none _ | .prim .except_ok _ | .prim .except_error _ => true
  | .prim .array_own [e] => needsAnnot e
  | .prim .array_to_list [e] => needsAnnot e
  | .construct .. => true
  -- a generic function with no arguments (`Array.instInhabited`): only the
  -- annotation instantiates it
  | .call _ [] => true
  | _ => false

/-- The annotation of `const n: T = e`, and whether the value is cast to `T`:
the printer's rules. -/
def annotFor (cx : Cx) (t : Ty) (e : IR.Expr) : Option Ty × Bool :=
  let copiesMutable := match e with | .var x => cx.muts.contains x | _ => false
  let builtAround := !(t matches .named ..) && mentionsUserType cx.types t && hasConstruct e
  let annot := if needsAnnot e || copiesMutable || builtAround ||
      (mentionsEnum cx.types t && !(t matches .named ..) && !(e matches .var _))
    then some t else none
  let isUnion := match t with
    | .named tn _ => match cx.types.get? tn with | some (.union ..) => true | _ => false
    | _ => false
  let cast := match e with | .var x => cx.muts.contains x && isUnion | _ => false
  (annot, cast)

/-- A literal. -/
def lowerLit : Lit → Option (TExpr × Nat)
  | .nat n => some (.big n, 20)
  | .str s => some (.str s, 20)
  | .char c => some (.str (String.singleton c), 20)
  | .bool b => some (.bool b, 20)
  | .unit => some (.undef, 20)
  | _ => none

/-- A structure literal in which two fields are copied from one variable
(`{ x with f := v }`), which the printer writes `{ ...x, f: v }`: refused. -/
def spreadRisk (fs : List (String × IR.Expr)) : Bool :=
  fs.any fun (_, e) => match e with
    | .field (.var y) _ =>
      (fs.filter fun (n, e2) => match e2 with
        | .field (.var y2) f2 => y2 == y && f2 == n
        | _ => false).length ≥ 2
    | _ => false

/-- The object literal or string of a `construct`, given its lowered fields. -/
def constructTpl (cx : Cx) (t : Name) (c : String) (fs : List (String × IR.Expr))
    (ps : List (String × TExpr)) : Option (TExpr × Nat) :=
  match cx.types.get? t with
  | some d@(.enum ..) =>
    if fs.isEmpty && (ctorNames d).contains c && tagsDistinct d then some (.str (ctorStr d c), 20) else none
  | some d@(.union ..) =>
    if (ctorNames d).contains c && tagsDistinct d then some (.obj (some (ctorStr d c)) ps, 20) else none
  | some (.struct ..) => if spreadRisk fs then none else some (.obj none ps, 20)
  | none => none

/-- Does the text of `e` begin with `{`? (An arrow body that does is parenthesized.) -/
def startsBrace : TExpr → Bool
  | .obj .. | .kv1 .. => true
  | .bin _ a _ | .member a _ | .prop a _ | .method a _ _ | .index a _ | .cast a _ | .asConst a
  | .nonnull a | .app a _ | .opq _ _ a => startsBrace a
  | _ => false

mutual
/-- Lower `e`: its tree and its precedence (20 is an atom). -/
def lowerE (cx : Cx) : IR.Expr → Option (TExpr × Nat)
  | .var n => some (.id n, 20)
  | .lit l => lowerLit l
  | .call f as => do
    let rs ← lowerEs cx as
    some (.call f (rs.map (wrapP · 1)), 19)
  | .field e f =>
    if f == "fst" || f == "snd" || f == "val" || f == "tag_" then none
    else do
      let r ← lowerE cx e
      some (.member (wrapP r 19) f, 19)
  | .construct t c fs => do
    let ps ← lowerFields cx fs
    constructTpl cx t c fs ps
  | .prim op as => do
    let rs ← lowerEs cx as
    primTpl op rs
  | .apply f as => do
    let rf ← lowerE cx f
    let rs ← lowerEs cx as
    some (.app (wrapP rf 19) (rs.map (wrapP · 1)), 19)
  | .lambda ps r [.return_ e] => do
    let used := countBlock none {} [.return_ e]
    let rb ← lowerE cx e
    let b := wrapP rb 2
    -- the printer parenthesizes a body that would read as a block
    some (.lam ps (ps.map fun (n, _) => used.contains n) r (if startsBrace b then .paren b else b), 2)
  | .lambda .. => none

/-- The operands, each lowered with its precedence. -/
def lowerEs (cx : Cx) : List IR.Expr → Option (List (TExpr × Nat))
  | [] => some []
  | e :: es => do
    let x ← lowerE cx e
    let xs ← lowerEs cx es
    some (x :: xs)

/-- The fields of an object literal (each at precedence 1). -/
def lowerFields (cx : Cx) : List (String × IR.Expr) → Option (List (String × TExpr))
  | [] => some []
  | (n, e) :: fs => do
    -- `fieldId` writes the field `tag` as `tag_`: a field named `tag_` could collide
    if n == "tag_" then none
    let x ← lowerE cx e
    let xs ← lowerFields cx fs
    some ((n, wrapP x 1) :: xs)
end

/-- The binding statements of an arm: every field it binds (`used`: the
printer prints only those its body reads). -/
def lowerBinds (x : String) (body : List Stmt) (bs : List (String × String)) : List TStmt :=
  let counts := countBlock none {} body
  bs.map fun (f, l) => .const l (counts.contains l) none (.member (.id x) f)

/-- Whether the arms are of constructors of `d`, bind nothing for an enum and
no local named `x`. -/
def armsOk (d : TypeDecl) (x : String) (arms : List Arm) : Bool :=
  arms.all fun a => match a with
    | .mk c bs _ =>
      (ctorNames d).contains c && bs.all (·.2 != x) &&
      (match d with | .enum .. => bs.isEmpty | _ => true)

mutual
/-- Lower a statement: zero (an `if` with nothing in it), one or more. -/
def lowerS (cx : Cx) : Stmt → Option (List TStmt)
  | .let_ n t e => do
    if !Ty.safe t || cx.muts.contains n then none else
    let v ← lowerE cx e
    let (annot, cast) := annotFor cx t e
    let v := wrapP v 1
    some [.const n true annot (if cast then .cast v t else v)]
  | .declare n t => if cx.muts.contains n then some [.letD n t] else none
  | .var_ n t e => do
    if !Ty.safe t || !cx.muts.contains n then none else
    let v ← lowerE cx e
    some [.letI n t (wrapP v 1)]
  | .assign ts => do
    if !(ts.all fun (n, _) => cx.muts.contains n) then none else
    let ps ← lowerFields cx ts
    match ps with
    | [(n, v)] => some [.assign n v]
    | _ => some [.assignMany (ps.map (·.1)) (ps.map (·.2))]
  | .match_ scrut ty arms dflt =>
    match scrut, ty with
    | .var x, .named n _ =>
      match cx.types.get? n with
      | some d =>
        match d with
        | .struct .. => none
        | _ =>
          if !tagsDistinct d || !armsOk d x arms then none else do
          let cs ← lowerArms cx d x arms
          let df ← match dflt with
            | some b => do
              let tb ← lowerB cx b
              some (TDefault.blk (tb ++ if terminates b then [] else [.brk]))
            | none => some (TDefault.bad n.toString (.id x))
          let disc := match d with | .enum .. => TExpr.id x | _ => TExpr.tagOf (.id x)
          some [.switch disc cs df]
      | none => none
    | _, _ => none
  | .if_ c t e => do
    let cs := wrapP (← lowerE cx c) 0
    let tb ← lowerB cx t
    let eb ← lowerB cx e
    -- an `else` that is one `if` is a chain (`else if`): the nested statement,
    -- already lowered, is `[]` where it prints nothing
    match e with
    | [.if_ ..] =>
      match eb with
      | [.ifS c' t' e'] => some [.ifS cs tb (.elif c' t' e')]
      | _ => if tb.isEmpty then some [] else some [.ifS cs tb .none]
    | _ =>
      if tb.isEmpty then
        if eb.isEmpty then some [] else some [.ifS (.un .not (.paren cs)) eb .none]
      else if eb.isEmpty then some [.ifS cs tb .none]
      else some [.ifS cs tb (.blk eb)]
  | .loop b => do some [.loop (← lowerB cx b)]
  | .continue_ => some [.cont]
  | .return_ e => do some [.ret (wrapP (← lowerE cx e) 0)]
  | .unreachable_ => some [.ret (.rt "unreachable" [])]

/-- A block: its statements in order. -/
def lowerB (cx : Cx) : List Stmt → Option (List TStmt)
  | [] => some []
  | s :: ss => do
    let x ← lowerS cx s
    let xs ← lowerB cx ss
    some (x ++ xs)

/-- The arms of a `switch`: each a case of its constructor's tag. -/
def lowerArms (cx : Cx) (d : TypeDecl) (x : String) : List Arm → Option (List (String × List TStmt))
  | [] => some []
  | .mk c bs b :: arms => do
    let tb ← lowerB cx b
    let rest ← lowerArms cx d x arms
    some ((ctorStr d c, lowerBinds x b bs ++ tb ++ (if terminates b then [] else [.brk])) :: rest)

end

mutual
/-- The names bound by `var_` and `declare` in a block (not looking into lambdas,
which this subset refuses). -/
def mutsB (acc : List String) : List Stmt → List String
  | [] => acc
  | st :: rest => mutsB (mutsS acc st) rest

def mutsS (acc : List String) : Stmt → List String
  | .var_ n _ _ | .declare n _ => n :: acc
  | .match_ _ _ arms d =>
    let acc := mutsArms acc arms
    match d with | some b => mutsB acc b | none => acc
  | .if_ _ t e => mutsB (mutsB acc t) e
  | .loop b => mutsB acc b
  | .let_ .. | .assign _ | .continue_ | .return_ _ | .unreachable_ => acc

def mutsArms (acc : List String) : List Arm → List String
  | [] => acc
  | .mk _ _ b :: arms => mutsArms (mutsB acc b) arms
end

/-- `d` with its unsigned fixed-width types read as `Nat` (both are written `bigint`). The
translator refuses fixed widths (`Ty.safe`), which the per-construct proof
(`Correctness/Target/TS/Calls.lean`) relies on; the checker (`TSCheck.chkFn`) compares a tree
with the declaration itself and keeps such values in range, so the backend lowers this copy
for it. -/
def eraseFixed (d : FnDecl) : FnDecl :=
  let f : Ty → Ty := fun
    | .uint b => if b == 8 || b == 16 || b == 32 || b == 64 then .nat else .uint b
    | .sint b => if b == 8 || b == 16 || b == 32 || b == 64 then .int else .sint b
    | t => t
  { d with params := d.params.map fun (n, t) => (n, f t), ret := f d.ret,
           body := mapTysBlock f d.body }

/-- Lower a function; `none` for a function outside the subset. -/
def lowerFn (types : Std.HashMap Name TypeDecl) (f : FnDecl) : Option TFn :=
  let cx : Cx := { types, muts := mutsB [] f.body }
  let names := (localsOfBlock (f.params.map (·.1)).toArray f.body).toList
  if !(f.params.all fun (_, t) => Ty.safe t) || !Ty.safe f.ret ||
      !(names.eraseDups.length == names.length) then none
  else
    match lowerB cx f.body with
    | some b =>
      let counts := countBlock none {} f.body
      some { decl := f, used := (f.params.map (·.1)).filter counts.contains, body := b }
    | none => none

/-- `lowerFn`, also for functions with a function type in the signature: the tree the
backend and the checker (`TSCheck.chkFn`) use. The checker's soundness does not depend on
the translator (it compares the tree with the declaration); `lowerFn` keeps `Ty.safe` for
the per-construct proof (`Correctness/Target/TS/Calls.lean`). -/
def lowerFnK (types : Std.HashMap Name TypeDecl) (f : FnDecl) : Option TFn :=
  let ok : Ty → Bool := fun t => Ty.safe t || (match t with | .fn .. => true | _ => false)
  let cx : Cx := { types, muts := mutsB [] f.body }
  let names := (localsOfBlock (f.params.map (·.1)).toArray f.body).toList
  if !(f.params.all fun (_, t) => ok t) || !ok f.ret ||
      !(names.eraseDups.length == names.length) then none
  else
    match lowerB cx f.body with
    | some b =>
      let counts := countBlock none {} f.body
      some { decl := f, used := (f.params.map (·.1)).filter counts.contains, body := b }
    | none => none

end Leanto.Backend.TS.Lower
