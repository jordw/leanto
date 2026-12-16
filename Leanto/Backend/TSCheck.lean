import Leanto.IR
import Leanto.Backend.TSAst
import Leanto.Backend.TSLower

/-!
# The checker that accepts a TypeScript tree for an IR function (proofs-0.8, link 3)

The TypeScript backend builds a body's tree with unproved code (`TS.lean`'s
`block`, which makes every decision of the text: parentheses, annotations, the
shape of an `if` chain). This file is the small part the proof is
about: `chkFn` compares a finished tree with the IR declaration it claims to
implement, node by node, and says yes only when the tree is that program written in
TypeScript. `Correctness/Target/TS/Check.lean` proves, once, that a tree it accepts
evaluates (`Correctness/Target/TS/Sem.lean`) to a host value representing what the IR
evaluator returns (`Rep`), for every function, every argument list and every fuel.

The check is structural on the IR: each IR form has the TypeScript forms that stand for
it, and the TypeScript tree's wrappers that mean nothing at run time (`paren`, `cast`)
are looked through (`strip`). What it knows of the program: the type declarations
(`types`, for constructors and `switch`es) and which functions have a checked tree
(`ok`: a call is accepted only of those).

Every function body is printed from its tree (`TS.fnDecl`); a tree this checker
accepts is in the checked path (`TS.treeLog`, verdict `tree`), and one it refuses is
printed all the same and reported as not proved (`rejected`).
-/

namespace Leanto.Backend.TS.Check

open Lean (Name)
open Leanto.IR
open Leanto.Backend.TS.Ast
open Leanto.Backend.TS.Lower

/-- What the checker knows of a host value beyond that it represents the IR's (`Rep`):
`solid`, not `null` or `undefined`; `ubig b`, a `bigint` in `[0, 2^b)`; `sbig b`, a
`bigint` in `[-2^(b-1), 2^(b-1))`; `lst`, a chain of cons cells (so the IR's value is a
list, not an array); `jarr`, a JavaScript array (so the IR's value is not a list); `opt`, a
tagged option (`{tag: "none"}` or `{tag: "some", val}`) of an IR option; `unbound`, a name
no binding of the environment has: an arrow's parameter outside its body (no host value is of
this kind); `estr`, a string (an enum's value: `a === b` on two of them compares the
constructors). A variable has one kind in a function (`kindsOf`). -/
inductive Kind where
  | any | solid | ubig (b : Nat) | sbig (b : Nat) | lst | jarr | opt | unbound | estr
  deriving DecidableEq, Repr, Inhabited

/-- A host value of kind `k` is one of kind `k'`. -/
def Kind.le (k k' : Kind) : Bool :=
  match k, k' with
  | _, .any => true
  | .solid, .solid | .ubig _, .solid | .sbig _, .solid | .lst, .solid | .jarr, .solid
  | .opt, .solid | .estr, .solid => true
  | .ubig b, .ubig b' | .sbig b, .sbig b' => b == b'
  | .lst, .lst | .jarr, .jarr | .opt, .opt | .unbound, .unbound | .estr, .estr => true
  | _, _ => false

/-- The kind a binding of type `t` must have: the IR wraps a number bound at a
fixed-width type and converts a list bound at an array type and back (`Eval.coerce`), which a
host value in range, or of the binding's kind, makes a no-op. -/
def tyKind : Ty → Kind
  | .uint b => .ubig b
  | .sint b => .sbig b
  | .list _ => .lst
  | .array _ => .jarr
  | _ => .any

/-- The kind of a parameter of type `t`: its binding's. -/
def paramKind (t : Ty) : Kind :=
  match t with
  | .uint b => .ubig b
  | .sint b => .sbig b
  | .list _ => .lst
  | .array _ => .jarr
  | _ => .any

/-- The type `t` is an enum of the program. -/
def isEnumTy (types : Std.HashMap Name TypeDecl) : Ty → Bool
  | .named n _ => match types.get? n with
    | some (.enum ..) => true
    | _ => false
  | _ => false

/-- The kind a field of type `t` holds: a list, an option or an array (its host form), or an
enum's string. -/
def fieldTyKind (types : Std.HashMap Name TypeDecl) (t : Ty) : Kind :=
  match t with
  | .list _ => .lst
  | .option _ => .opt
  | .array _ => .jarr
  | t => if isEnumTy types t then .estr else .any

/-- The kind of the values a field named `f` holds: the one every declared field of that name
agrees on (`any` if they differ, or for a name the host forms of lists and options use). A
record's representation states it of each field (`RepF`), and a construction is checked at
it, so it holds whatever this function says: it decides only what is accepted. -/
def fieldKind (types : Std.HashMap Name TypeDecl) (f : String) : Kind :=
  if f == "head" || f == "tail" || f == "val" || f == "tag_" then .any else
  let ks : List Kind := types.toList.flatMap fun (_, d) => match d with
    | .struct _ _ fl => fl.filterMap fun fd => if fd.name == f then some (fieldTyKind types fd.ty) else none
    | .union _ _ cs => cs.flatMap fun c =>
        c.fields.filterMap fun fd => if fd.name == f then some (fieldTyKind types fd.ty) else none
    | .enum .. => []
  match ks with
  | k :: rest => if rest.all (· == k) then k else .any
  | [] => .any

/-- The widths the IR evaluates (`uops`, `sops`). -/
def widthOk (b : Nat) : Bool := b == 8 || b == 16 || b == 32 || b == 64

/-- A binding of type `t` at kind `k`: the IR's `coerce` leaves a value of kind `k`
represented by the same host value. -/
def tyKindOk (t : Ty) (k : Kind) : Bool :=
  match t with
  | .uint b => widthOk b && k == .ubig b
  | .sint b => widthOk b && k == .sbig b
  | .float | .fn .. | .strBuf => false
  | .list _ => k == .lst
  | .array _ => k == .jarr
  | .option _ => k == .any || k == .solid || k == .opt
  | .named .. => k == .any || k == .solid || k == .estr
  | _ => k == .any || k == .solid

/-- What the checker knows of the program. -/
structure CCx where
  types : Std.HashMap Name TypeDecl
  /-- The functions with a checked tree: a call of any other is refused. -/
  ok : Name → Bool
  /-- The kinds of a callee's parameters and of its result (`sigKindsC`, `tyKind`). -/
  sig : Name → Option (List Kind × Kind) := fun _ => none
  /-- The kind of each variable of the function being checked (`kindsOf`). -/
  kind : String → Kind := fun _ => .any
  /-- The kind of the function's result. -/
  ret : Kind := .any

/-! ## Tables (the proof shows each is the table its lemmas are about) -/

/-- The binary primitives written as one host operator. -/
def binPrim : Prim → Option BinOp
  | .nat_add => some .add | .nat_mul => some .mul | .nat_eq => some .eqq
  | .nat_lt => some .lt | .nat_le => some .le
  | .string_append => some .add | .string_eq => some .eqq | .char_eq => some .eqq
  | .int_add => some .add | .int_sub => some .sub | .int_mul => some .mul
  | .int_eq => some .eqq | .int_lt => some .lt | .int_le => some .le
  | _ => none

/-- The binary primitives written as one runtime call. -/
def rtPrim : Prim → Option String
  | .nat_sub => some "natSub" | .nat_div => some "natDiv" | .nat_mod => some "natMod"
  | .int_div => some "intDiv" | .int_mod => some "intMod"
  | _ => none

/-- The primitives written as an `opq` node whose host model is proved. -/
def opqPrims : List Prim :=
  [.nat_repr, .int_repr, .panic_unless, .string_length, .char_to_nat, .char_of_nat, .int_neg,
   .string_utf8_size, .string_get, .string_is_valid, .string_prev, .string_extract,
   .string_push, .string_singleton, .string_to_list, .string_of_list, .char_lt, .char_le,
   .nat_max, .nat_min, .string_lt, .string_contains, .string_split_on, .list_reverse,
   .list_head_d, .list_replicate, .list_range, .string_intercalate, .list_cons, .array_push,
   .list_append, .array_set, .array_get_d, .option_none, .option_get_d, .option_some,
   .option_is_some, .option_is_none, .list_length, .array_size, .list_is_empty,
   .array_to_list]

/-- The `opq` primitives whose host result is never `null` or `undefined`: all but those
that pass an operand through. -/
def opqSolid : Prim → Bool
  | .panic_unless | .list_head_d | .array_get_d | .option_get_d => false
  | _ => true

/-- The kinds an `opq` primitive's operands must have for its host value to be of the
sequence kind `k` (`lst` or `jarr`): its host model gives a sequence of the kind of an
operand, or always of one kind (`Host.lean`). -/
def opqSeqArgs : Prim → Kind → Option (List Kind)
  | .list_cons, .lst => some [.any, .lst]
  | .list_cons, .jarr => some [.any, .jarr]
  | .list_reverse, .lst => some [.lst]
  | .list_reverse, .jarr => some [.jarr]
  | .list_append, .lst => some [.lst, .any]
  | .list_append, .jarr => some [.jarr, .jarr]
  | .array_push, .jarr => some [.any, .any]
  | .array_set, .jarr => some [.any, .any, .any]
  | .list_range, .lst => some [.any]
  | .list_replicate, .lst => some [.any, .any]
  | .string_to_list, .lst => some [.any]
  | .string_split_on, .lst => some [.any, .any]
  | .array_to_list, .lst => some [.jarr]
  | .array_to_list, .jarr => some [.lst]
  | _, _ => none

/-- The number of operands of each of `opqPrims`. -/
def opqArity : Prim → Nat
  | .nat_repr | .int_repr | .string_length | .char_to_nat | .char_of_nat | .int_neg
  | .string_utf8_size | .string_singleton | .string_to_list | .string_of_list
  | .list_reverse | .list_range | .option_some | .option_is_some | .option_is_none
  | .list_length | .array_size | .list_is_empty | .array_to_list => 1
  | .panic_unless | .string_extract | .array_set | .array_get_d => 3
  | .string_get | .string_is_valid | .string_prev | .string_push | .char_lt | .char_le
  | .nat_max | .nat_min | .string_lt | .string_contains | .string_split_on | .list_head_d
  | .list_replicate | .string_intercalate | .list_cons | .array_push | .list_append
  | .option_get_d => 2
  | _ => 0

/-- The constructor names the IR evaluator gives to values that are not user records. -/
def builtinCtorsC : List String := ["none", "some", "nil", "cons", "error", "ok", "mk", "true", "false"]

/-- Whether a declaration is an enum. -/
def isEnumC : TypeDecl → Bool
  | .enum .. => true
  | _ => false

/-- Every constructor of an enum or union of the program, with its string and kind. -/
def ctorLabelsC (types : Std.HashMap Name TypeDecl) : List (String × String × Bool) :=
  types.toList.flatMap fun (_, d) => (ctorNames d).map fun c => (c, ctorStr d c, isEnumC d)

/-- Two enum constructors of the program have the same name exactly when they have the same
string: so `===` on two enum values (strings) is the IR's `enum_eq` (on constructor names). -/
def enumCoherentC (types : Std.HashMap Name TypeDecl) : Bool :=
  (ctorLabelsC types).all fun (c, l, e) => !e ||
    (ctorLabelsC types).all fun (c', l', e') => !e' || ((c == c') == (l == l'))

/-- No value of another type takes an arm of a `switch` on `d` (see `Rep`). -/
def armsCoherentC (types : Std.HashMap Name TypeDecl) (d : TypeDecl) (arms : List Arm) : Bool :=
  arms.all fun
    | .mk c _ _ =>
      !(builtinCtorsC.contains c) &&
      (ctorLabelsC types).all fun (c', l', k') =>
        ((c == c') == (ctorStr d c == l')) && (!(c == c') || k' == isEnumC d)

/-! ## Small shapes -/

/-- A tree without the wrappers that mean nothing at run time. -/
def strip : TExpr → TExpr
  | .paren e => strip e
  | .cast e _ => strip e
  | e => e

/-- The tree is the variable `x`. -/
def isId (x : String) : TExpr → Bool
  | .id y => x == y
  | _ => false

/-- `n` is a number literal `k`. -/
def isNum (k : Nat) : TExpr → Bool
  | .num n => n == k
  | _ => false

/-- The statement binding an arm's field `f` to the local `l` in a `switch` on `x`. -/
def isBind (x f l : String) (u : Bool) : TStmt → Bool
  | .const l' u' none (.member (.id y) f') => l == l' && u == u' && x == y && f == f'
  | _ => false

/-- The statements binding an arm's fields: `lowerBinds`. -/
def bindsOk (x : String) (b : List Stmt) : List (String × String) → List TStmt → Bool
  | [], [] => true
  | (f, l) :: bs, s :: ss => isBind x f l ((countBlock none {} b).contains l) s && bindsOk x b bs ss
  | _, _ => false

/-- The structure or constructor a construct names, and the object or string written. -/
def consOk (cx : CCx) (tn : Name) (c : String) (tag : Option String) : Bool :=
  match cx.types.get? tn with
  | some (.struct ..) => tag.isNone && c == "mk"
  | some d@(.union ..) => tag == some (ctorStr d c) && (ctorNames d).contains c && tagsDistinct d
  | _ => false

def enumOk (cx : CCx) (tn : Name) (c s : String) : Bool :=
  match cx.types.get? tn with
  | some d@(.enum ..) => s == ctorStr d c && (ctorNames d).contains c && tagsDistinct d
  | _ => false

/-- A `bigint` literal is of kind `k`. -/
def bigFits (k : Kind) (i : Int) : Bool :=
  match k with
  | .any | .solid => true
  | .lst | .jarr | .opt | .unbound | .estr => false
  | .ubig b => decide (0 ≤ i) && decide (i < 2 ^ b)
  | .sbig b => decide (-(2 ^ (b - 1)) ≤ i) && decide (i < 2 ^ (b - 1))


/-! ## The check -/

mutual
/-- The tree `t` is the IR expression `e`, with a host value of kind `k`. -/
def chkE (cx : CCx) (k : Kind) (t : TExpr) : Expr → Bool
  | .var y => match strip t with
    | .id x => x == y && (cx.kind y).le k
    | _ => false
  | .lit l => match strip t, l with
    | .big n, .nat m => n == m && bigFits k n
    | .str s, .str s' => s == s' && Kind.solid.le k
    | .str s, .char c => s == String.singleton c && Kind.solid.le k
    | .bool b, .bool b' => b == b' && Kind.solid.le k
    | .undef, .unit => k == .any
    | _, _ => false
  | .call f as => match strip t with
    | .call g ts => f == g && cx.ok f &&
      (match cx.sig f with
       | some (ks, r) => r.le k && chkEsK cx ks ts as
       | none => false)
    | _ => false
  | .field e f => match strip t with
    | .member t' g => f == g && f != "fst" && f != "snd" && f != "val" && f != "tag_" &&
      ((fieldKind cx.types f).le k && chkE cx .any t' e)
    | _ => false
  | .construct tn c fs => match strip t with
    | .obj tag ps => Kind.solid.le k && consOk cx tn c tag && chkFs cx ps fs
    | .str s => (Kind.estr.le k) && enumOk cx tn c s && chkFs cx [] fs
    | _ => false
  | .prim op as =>
    match op with
    | .uint b o => widthOk b && (
      if o == "to_nat" then (Kind.ubig b).le k && chkEsK cx [.ubig b] [t] as else
      match strip t with
      | .gcall "BigInt.asUintN" [.num b', inner] => b' == b && (Kind.ubig b).le k &&
        (if o == "of_nat" then chkEsK cx [.any] [inner] as else
         match inner with
         | .bin bo x y =>
           (o == "add" && decide (bo = .add) || o == "sub" && decide (bo = .sub) || o == "mul" && decide (bo = .mul)) &&
             chkEsK cx [.ubig b, .ubig b] [x, y] as
         | _ => false)
      | .bin bo x y => Kind.solid.le k &&
        (o == "eq" && decide (bo = .eqq) || o == "lt" && decide (bo = .lt) || o == "le" && decide (bo = .le)) &&
          chkEsK cx [.ubig b, .ubig b] [x, y] as
      | .rt f xs => (Kind.ubig b).le k &&
        (o == "div" && f == "natDiv" || o == "mod" && f == "natMod") &&
          chkEsK cx [.ubig b, .ubig b] xs as
      | _ => false)
    | .sint b o => widthOk b && (
      if o == "to_int" then (Kind.sbig b).le k && chkEsK cx [.sbig b] [t] as else
      match strip t with
      | .gcall "BigInt.asIntN" [.num b', inner] => (Kind.sbig b').le k && (
        if o == "of_nat" || o == "of_int" then b' == b && chkEsK cx [.any] [inner] as
        else if o == "to_sint" ++ toString b' then widthOk b' && chkEsK cx [.sbig b] [inner] as
        else b' == b && match inner with
          | .bin bo x y =>
            (o == "add" && decide (bo = .add) || o == "sub" && decide (bo = .sub) || o == "mul" && decide (bo = .mul)) &&
              chkEsK cx [.sbig b, .sbig b] [x, y] as
          | .rt f xs => (o == "div" && f == "sintDiv" || o == "mod" && f == "sintMod") &&
              chkEsK cx [.sbig b, .sbig b] xs as
          | _ => false)
      | .bin bo x y => Kind.solid.le k &&
        (o == "eq" && decide (bo = .eqq) || o == "lt" && decide (bo = .lt) || o == "le" && decide (bo = .le)) &&
          chkEsK cx [.sbig b, .sbig b] [x, y] as
      | .rt f xs => Kind.solid.le k && o == "to_nat" && f == "sintToNat" && chkEsK cx [.sbig b] xs as
      | _ => false)
    | _ =>
      if decide (op = .int_of_nat) then chkEsK cx [k] [t] as else
      match strip t with
      | .bin o x y => Kind.solid.le k && (
        ((decide (binPrim op = some o) || (decide (op = .bool_and) && decide (o = .and)) || (decide (op = .bool_or) && decide (o = .or))) &&
          chkEs cx [x, y] as) ||
        -- `a === b` and `a !== b` (`!(enum_eq a b)`) on two strings of enum values
        (enumCoherentC cx.types &&
          ((decide (op = .enum_eq) && decide (o = .eqq) && chkEsK cx [.estr, .estr] [x, y] as) ||
           (decide (op = .bool_not) && decide (o = .neq) && match as with
             | [.prim .enum_eq ab] => chkEsK cx [.estr, .estr] [x, y] ab
             | _ => false))))
      | .un .not x => Kind.solid.le k && (decide (op = .bool_not) && chkEs cx [x] as)
      | .rt f xs =>
        -- the list cursors over a chain: `rt.listDone(xs, i)`, `rt.listAt(xs, i)`, `rt.listDrop(xs, i)`
        (((decide (op = .list_done) && f == "listDone" && Kind.solid.le k) ||
          (decide (op = .list_at) && f == "listAt" && k == .any) ||
          (decide (op = .list_drop) && f == "listDrop" && Kind.lst.le k)) &&
          chkEsK cx [.lst, .any] xs as) ||
        (Kind.solid.le k || (k == .lst && f == "nil")) && (
        ((rtPrim op == some f && xs.length == 2) ||
          ((decide (op = .int_to_nat) && f == "intToNat" || decide (op = .int_nat_abs) && f == "intNatAbs") &&
            xs.length == 1) ||
          -- `rt.nil()`: the empty chain
          (decide (op = .list_nil) && f == "nil" && xs.length == 0)) && chkEs cx xs as)
      | .opq op' xs _ => decide (op = op') && opqPrims.any (· == op) && as.length == opqArity op &&
        (((k == .any || (Kind.solid.le k && opqSolid op)) && chkEs cx xs as) ||
         (match opqSeqArgs op k with
          | some ks => chkEsK cx ks xs as
          | none => false) ||
         -- `rt.some(x)`, `rt.none()`: a tagged option of an IR option
         (k == .opt && (decide (op = .option_some) || decide (op = .option_none)) && chkEs cx xs as))
      | .index x i => k == .any && (
        ((decide (op = .prod_fst) && isNum 0 i) || (decide (op = .prod_snd) && isNum 1 i)) && chkEs cx [x] as)
      | .arr [] => (Kind.solid.le k || k == .jarr) && (decide (op = .array_empty) && chkEs cx [] as)
      | .asConst (.arr [x, y]) => Kind.solid.le k && (decide (op = .prod_mk) && chkEs cx [x, y] as)
      | .kv1 k' x => Kind.solid.le k && (
        ((decide (op = .except_ok) && k' == "ok") || (decide (op = .except_error) && k' == "error")) &&
        chkEs cx [x] as)
      -- `rt.listMap((x) => body, xs)`, `rt.listFoldl((a, x) => body, init, xs)`: a lambda whose
      -- body is one `return`, written in place. Its parameters are bound nowhere else in the
      -- function (kind `unbound`: no binding of the environment where the lambda is evaluated
      -- has their names, so the IR's closure, which binds them after the captured environment,
      -- reads the same values as the arrow); the body is checked with them bound, an element at
      -- kind `any` (a type whose binding the IR's `coerce` leaves alone) and an accumulator at
      -- its type's kind, and returns a value its return type leaves alone.
      | .hof f ps us _ body targs =>
        match as, ps, targs with
        | [.lambda [(x, tx)] r [.return_ b], xs], [(x', _)], [txs] =>
          us == [true] && x == x' && cx.kind x == .unbound && tyKindOk tx .any &&
          ((decide (op = .list_map) && f == "listMap" && tyKindOk r (tyKind r) &&
              Kind.lst.le k && chkE cx .lst txs xs &&
              chkE { cx with kind := fun n => if n == x then .any else cx.kind n } (tyKind r) body b) ||
            (decide (op = .list_filter) && f == "listFilter" && tyKindOk r .any &&
              Kind.lst.le k && chkE cx .lst txs xs &&
              chkE { cx with kind := fun n => if n == x then .any else cx.kind n } .any body b) ||
            (decide (op = .list_find) && f == "listFind" && tyKindOk r .any &&
              Kind.opt.le k && chkE cx .lst txs xs &&
              chkE { cx with kind := fun n => if n == x then .any else cx.kind n } .any body b) ||
            (decide (op = .list_filter_map) && f == "listFilterMap" && tyKindOk r .opt &&
              Kind.lst.le k && chkE cx .lst txs xs &&
              chkE { cx with kind := fun n => if n == x then .any else cx.kind n } .opt body b) ||
            (decide (op = .option_map) && f == "optionMapT" && tyKindOk r (tyKind r) &&
              Kind.opt.le k && chkE cx .opt txs xs &&
              chkE { cx with kind := fun n => if n == x then .any else cx.kind n } (tyKind r) body b))
        | [xs, .lambda [(x, tx)] r [.return_ b]], [(x', _)], [txs] =>
          us == [true] && x == x' && cx.kind x == .unbound && tyKindOk tx .any &&
          tyKindOk r .any && Kind.any.le k && chkE cx .lst txs xs &&
          chkE { cx with kind := fun n => if n == x then .any else cx.kind n } .any body b &&
          ((decide (op = .list_all) && f == "listAll") || (decide (op = .list_any) && f == "listAny"))
        | [.lambda [(a, ta), (x, tx)] r [.return_ b], init, xs], [(a', _), (x', _)], [tinit, txs] =>
          decide (op = .list_foldl) && f == "listFoldl" && us == [true, true] &&
          a == a' && x == x' && a != x && cx.kind a == .unbound && cx.kind x == .unbound &&
          tyKindOk tx .any && tyKindOk ta (tyKind ta) && tyKindOk r (tyKind ta) &&
          (tyKind ta).le k && chkE cx (tyKind ta) tinit init && chkE cx .lst txs xs &&
          chkE { cx with kind := fun n => if n == x then .any else if n == a then tyKind ta else cx.kind n }
            (tyKind ta) body b
        | _, _, _ => false
      -- `xs[Number(i)]!`: an element of an array (`array_get`; `xs` a JavaScript array)
      | .nonnull (.index xs (.gcall "Number" [i])) => k == .any && decide (op = .array_get) &&
        chkEsK cx [.jarr, .any] [xs, i] as
      -- `0n`: a cursor's start (`index_zero`)
      | .big n => n == 0 && decide (op = .index_zero) && as.isEmpty && bigFits k 0
      | _ => false
  | _ => false

/-- The trees `ts` are the IR expressions `es`, each of kind `any`. -/
def chkEs (cx : CCx) : List TExpr → List Expr → Bool
  | [], [] => true
  | t :: ts, e :: es => chkE cx .any t e && chkEs cx ts es
  | _, _ => false

/-- The trees `ts` are the IR expressions `es`, of the kinds `ks`. -/
def chkEsK (cx : CCx) : List Kind → List TExpr → List Expr → Bool
  | [], [], [] => true
  | k :: ks, t :: ts, e :: es => chkE cx k t e && chkEsK cx ks ts es
  | _, _, _ => false

/-- An object's properties are the fields of a construct, in order. -/
def chkFs (cx : CCx) : List (String × TExpr) → List (String × Expr) → Bool
  | [], [] => true
  | (n, t) :: ps, (m, e) :: fs =>
    n == m && n != "tag_" && chkE cx (fieldKind cx.types n) t e && chkFs cx ps fs
  | _, _ => false
end

/-- An arm of the constructor `nm`. -/
def armIs (nm : String) : Arm → Bool
  | .mk c _ _ => c == nm

/-- A `match` on a list held by the variable `x`, written as a test of its tag
`x.tag === "nil"` (or `!==`, `o`). -/
def listShape (sc : Expr) (mty : Ty) (c : TExpr) : Option (String × BinOp) :=
  match sc, mty, c with
  | .var x, .list _, .bin o (.tagOf (.id y)) (.str "nil") => if y == x then some (x, o) else none
  | _, _, _ => none

/-- The branches of a `match` on a list (`TS.lean`, `matchOn`): `if (x.tag === "nil") { nil }
else { cons }`, either branch empty, or `if (x.tag !== "nil") { cons }` when the nil branch
writes nothing. The tree blocks of the nil and the cons arms. -/
def listBranches : BinOp → List TStmt → TElse → Option (List TStmt × List TStmt)
  | .eqq, tn, .blk tc => some (tn, tc)
  | .eqq, tn, .none => some (tn, [])
  | .neq, tc, .none => some ([], tc)
  | _, _, _ => none

/-- A `match` on an option held by the variable `x`, written as a test of its tag
`x.tag === "none"` (or `!==`, `o`). -/
def optShape (sc : Expr) (mty : Ty) (c : TExpr) : Option (String × BinOp) :=
  match sc, mty, c with
  | .var x, .option _, .bin o (.tagOf (.id y)) (.str "none") => if y == x then some (x, o) else none
  | _, _, _ => none

mutual
/-- The tree statement `s` is the IR statement `st`. -/
def chkS (cx : CCx) (s : TStmt) : Stmt → Bool
  | .let_ n ty e => match s with
    | .const m u _ v => m == n && u && tyKindOk ty (cx.kind n) && chkE cx (cx.kind n) v e
    | _ => false
  | .var_ n ty e => match s with
    | .letI m _ v => m == n && tyKindOk ty (cx.kind n) && chkE cx (cx.kind n) v e
    | _ => false
  | .declare n _ => match s with
    | .letD m _ => m == n && cx.kind n != .unbound
    | _ => false
  | .assign ts => match s with
    | .assign m v => chkAs cx [m] [v] ts
    | .assignMany ns vs => chkAs cx ns vs ts
    | _ => false
  | .return_ e => match s with
    | .ret v => chkE cx cx.ret v e
    | _ => false
  | .unreachable_ => match s with
    | .ret (.rt "unreachable" []) => true
    | _ => false
  | .continue_ => match s with
    | .cont => true
    | _ => false
  | .loop b => match s with
    | .loop tb => chkB cx tb b
    | _ => false
  | .if_ c t e => match s with
    | .ifS tc tt te =>
      (chkE cx .any tc c && chkB cx tt t &&
        (match te with
         | .none => chkB cx [] e
         | .blk b => chkB cx b e
         | .elif c2 t2 e2 => chkB cx [.ifS c2 t2 e2] e)) ||
      (match tc, te with
       | .un .not (.paren x), .none => chkE cx .any x c && chkB cx [] t && chkB cx tt e
       | _, _ => false)
    | _ => false
  | .match_ sc mty arms dflt => match s with
    -- a list held by a variable of kind `lst` (an IR list, a chain): the arm the IR takes
    -- for `nil` and for `cons`, else the default, is the branch of the tag
    | .ifS c t1 te =>
      match listShape sc mty c, optShape sc mty c, dflt with
      | some (x, o), _, none =>
        match listBranches o t1 te with
        | some (tn, tc) => cx.kind x == .lst && chkListArms cx x tn tc false false arms
        | none => false
      | some (x, o), _, some db =>
        match listBranches o t1 te with
        | some (tn, tc) =>
          cx.kind x == .lst && chkListArms cx x tn tc false false arms &&
          (arms.any (armIs "nil") || chkB cx tn db) &&
          (arms.any (armIs "cons") || chkB cx tc db)
        | none => false
      -- an option held by a variable of kind `opt`: the same, with `none` and `some`
      | none, some (x, o), none =>
        match listBranches o t1 te with
        | some (tn, tc) => cx.kind x == .opt && chkOptArms cx x tn tc false false arms
        | none => false
      | none, some (x, o), some db =>
        match listBranches o t1 te with
        | some (tn, tc) =>
          cx.kind x == .opt && chkOptArms cx x tn tc false false arms &&
          (arms.any (armIs "none") || chkB cx tn db) &&
          (arms.any (armIs "some") || chkB cx tc db)
        | none => false
      | none, none, _ => false
    | .switch disc cs (.bad tn (.id y)) => match sc, mty, dflt with
      | .var x, .named n _, none =>
        match cx.types.get? n with
        | some d =>
          (match d with | .struct .. => false | _ => true) &&
          tagsDistinct d && armsOk d x arms && armsCoherentC cx.types d arms &&
          arms.all (fun | .mk _ bs _ => bs.all fun q => cx.kind q.2 == .any) &&
          (match d, disc with
           | .enum .., .id z => z == x
           | .union .., .tagOf (.id z) => z == x
           | _, _ => false) &&
          tn == n.toString && y == x && chkArms cx x d cs arms
        | none => false
      | _, _, _ => false
    | _ => false

/-- The names and values of a (simultaneous) assignment. -/
def chkAs (cx : CCx) : List String → List TExpr → List (String × Expr) → Bool
  | [], [], [] => true
  | n :: ns, v :: vs, (m, e) :: ts => n == m && chkE cx (cx.kind n) v e && chkAs cx ns vs ts
  | _, _, _ => false

/-- The cases of a `switch` on `x` (a value of `d`) are the arms of the match, in order:
the label is the constructor's string, then the arm's bindings (`lowerBinds`), the block,
and `break;` unless the block never falls through (`terminates`). -/
def chkArms (cx : CCx) (x : String) (d : TypeDecl) : List (String × List TStmt) → List Arm → Bool
  | [], [] => true
  | (lab, body) :: cs, .mk c bs b :: arms =>
    lab == ctorStr d c &&
    (let pre := body.take bs.length
     let rest := body.drop bs.length
     bindsOk x b bs pre &&
     (if terminates b then chkB cx rest b
      else rest.getLast? matches some .brk && chkB cx rest.dropLast b)) &&
    chkArms cx x d cs arms
  | _, _ => false

/-- The arms of a `match` on a list against the branches `tn` (nil) and `tc` (cons): the
first arm of each name (the one the IR takes; `seenN`, `seenC`: one came before) is its
branch, the nil arm binding nothing and the cons arm its fields first (`lowerBinds`: no
local named `x`, the head of kind `any`, the tail of kind `any` or `lst`). -/
def chkListArms (cx : CCx) (x : String) (tn tc : List TStmt) : Bool → Bool → List Arm → Bool
  | _, _, [] => true
  | seenN, seenC, .mk c bs b :: arms =>
    (if c == "nil" && !seenN then bs.isEmpty && chkB cx tn b
     else if c == "cons" && !seenC then
       bs.all (fun q => q.2 != x && (cx.kind q.2 == .any || (q.1 == "tail" && cx.kind q.2 == .lst))) &&
       bindsOk x b bs (tc.take bs.length) && chkB cx (tc.drop bs.length) b
     else true) &&
    chkListArms cx x tn tc (seenN || c == "nil") (seenC || c == "cons") arms

/-- The arms of a `match` on an option against the branches `tn` (none) and `tc` (some), as
`chkListArms`: the `some` arm binds its field `val` at kind `any`. -/
def chkOptArms (cx : CCx) (x : String) (tn tc : List TStmt) : Bool → Bool → List Arm → Bool
  | _, _, [] => true
  | seenN, seenS, .mk c bs b :: arms =>
    (if c == "none" && !seenN then bs.isEmpty && chkB cx tn b
     else if c == "some" && !seenS then
       bs.all (fun q => q.2 != x && cx.kind q.2 == .any) &&
       bindsOk x b bs (tc.take bs.length) && chkB cx (tc.drop bs.length) b
     else true) &&
    chkOptArms cx x tn tc (seenN || c == "none") (seenS || c == "some") arms

/-- The tree block `tb` is the IR block `b`. An IR `if` whose branches write nothing is
left out of the tree (its condition has no effect). -/
def chkB (cx : CCx) (tb : List TStmt) : List Stmt → Bool
  | [] => tb.isEmpty
  | st :: rest =>
    (match tb with
     | s :: tb' => chkS cx s st && chkB cx tb' rest
     | [] => false) ||
    (emptyIf cx st && chkB cx tb rest)

/-- An IR `if` with nothing written in either branch. -/
def emptyIf (cx : CCx) : Stmt → Bool
  | .if_ _ t e => chkB cx [] t && chkB cx [] e
  | _ => false
end

/-! ## The kinds of a function's variables -/

/-- An expression whose host value is never `null` or `undefined`, given the kinds of the
variables bound so far (a guess: `chkE` checks). -/
def solidish (acc : List (String × Kind)) : Expr → Bool
  | .var y => acc.lookup y == some .solid
  | .lit .unit => false
  | .lit _ | .construct .. => true
  | .prim op _ => (binPrim op).isSome || (rtPrim op).isSome ||
    [Prim.bool_not, .bool_and, .bool_or, .list_length, .array_size, .list_nil,
     .array_empty, .prod_mk, .except_ok, .except_error, .list_is_empty, .int_to_nat,
     .int_nat_abs].contains op || (opqPrims.contains op && opqSolid op)
  | _ => false

mutual
/-- The block matches on the variable `n` as an option (a `match` whose scrutinee is `n`). -/
def matchesOptB (n : String) : List Stmt → Bool
  | [] => false
  | st :: rest => matchesOptS n st || matchesOptB n rest

def matchesOptS (n : String) : Stmt → Bool
  | .match_ (.var x) (.option _) arms d =>
    x == n || matchesOptArms n arms || (match d with | some b => matchesOptB n b | none => false)
  | .match_ _ _ arms d => matchesOptArms n arms || (match d with | some b => matchesOptB n b | none => false)
  | .loop b => matchesOptB n b
  | .if_ _ t e => matchesOptB n t || matchesOptB n e
  | _ => false

def matchesOptArms (n : String) : List Arm → Bool
  | [] => false
  | .mk _ _ b :: arms => matchesOptB n b || matchesOptArms n arms
end

/-- An expression of enum type whose host value is a string, given the kinds of the variables
bound so far (a guess: `chkE` checks): a constructor, a variable or a field of kind `estr`. -/
def estrish (types : Std.HashMap Name TypeDecl) (acc : List (String × Kind)) (t : Ty) : Expr → Bool
  | .var y => isEnumTy types t && acc.lookup y == some .estr
  | .construct .. => isEnumTy types t
  | .field _ f => isEnumTy types t && fieldKind types f == .estr
  | _ => false

/-- An expression of option type that is an IR option with a tagged host value, given the
kinds of the variables bound so far (a guess: `chkE` checks): `some x`, `none`, a variable
of kind `opt`, or a call of a function whose result is of kind `opt`. -/
def optish (types : Std.HashMap Name TypeDecl) (acc : List (String × Kind)) (t : Ty) : Expr → Bool
  | .var y => (t matches .option _) && acc.lookup y == some .opt
  | .prim op _ => (t matches .option _) && (op == .option_some || op == .option_none)
  | .field _ f => (t matches .option _) && fieldKind types f == .opt
  | _ => false

mutual
/-- The expressions a block assigns to the variable `n`. -/
def assignsB (n : String) : List Stmt → List Expr
  | [] => []
  | st :: rest => assignsS n st ++ assignsB n rest

def assignsS (n : String) : Stmt → List Expr
  | .assign ts => ts.filterMap fun (m, e) => if m == n then some e else none
  | .match_ _ _ arms d => assignsArms n arms ++ (match d with | some b => assignsB n b | none => [])
  | .loop b => assignsB n b
  | .if_ _ t e => assignsB n t ++ assignsB n e
  | _ => []

def assignsArms (n : String) : List Arm → List Expr
  | [] => []
  | .mk _ _ b :: arms => assignsB n b ++ assignsArms n arms
end

/-- The kind of a parameter of type `t` (in a function with body `b`, parameter `n`): its
type's (`paramKind`), or `opt` for an option the body matches on (a caller passes an IR
option: `chkEsK` at the callee's kinds). -/
def paramKindIn (b : List Stmt) (n : String) (t : Ty) : Kind :=
  match t with
  | .option _ => if matchesOptB n b then .opt else paramKind t
  | _ => paramKind t

/-- The kinds of the fields an arm binds: the tail of a list is a chain of an IR list. -/
def armKinds : Ty → List (String × String) → List (String × Kind)
  | .list _, bs => bs.filterMap fun (f, l) => if f == "tail" then some (l, .lst) else none
  | _, _ => []

mutual
/-- The kinds the bindings of a block give their variables, in order. -/
def kindsB (types : Std.HashMap Name TypeDecl) (body : List Stmt) (acc : List (String × Kind)) :
    List Stmt → List (String × Kind)
  | [] => acc
  | st :: rest => kindsB types body (kindsS types body acc st) rest

def kindsS (types : Std.HashMap Name TypeDecl) (body : List Stmt) (acc : List (String × Kind)) :
    Stmt → List (String × Kind)
  | .let_ n t e =>
    acc ++ [(n, match tyKind t with
      | .any => if optish types acc t e then .opt else if estrish types acc t e then .estr
        else if solidish acc e then .solid else .any
      | k => k)]
  | .var_ n t e =>
    -- an enum every value of which is a string
    let es := e :: assignsB n body
    acc ++ [(n, if es.all (estrish types acc t) then .estr else tyKind t)]
  | .declare n t =>
    -- an option every assignment of which is an IR option with a tagged host value; an enum
    -- every assignment of which is a string
    let es := assignsB n body
    acc ++ [(n, if (t matches .option _) && !es.isEmpty && es.all (optish types acc t) then .opt
      else if !es.isEmpty && es.all (estrish types acc t) then .estr
      else tyKind t)]
  | .loop b => kindsB types body acc b
  | .if_ _ t e => kindsB types body (kindsB types body acc t) e
  | .match_ _ mty arms d =>
    kindsArms types body mty (match d with | some b => kindsB types body acc b | none => acc) arms
  | _ => acc

def kindsArms (types : Std.HashMap Name TypeDecl) (body : List Stmt) (mty : Ty)
    (acc : List (String × Kind)) : List Arm → List (String × Kind)
  | [] => acc
  | .mk _ bs b :: arms => kindsArms types body mty (kindsB types body (acc ++ armKinds mty bs) b) arms
end

mutual
/-- The parameters of the lambdas of an expression (a guess for `kindsOf`: `chkE` checks). -/
def lamParamsE : Expr → List String
  | .var _ | .lit _ => []
  | .call _ as | .prim _ as => lamParamsEs as
  | .apply f as => lamParamsE f ++ lamParamsEs as
  | .field e _ => lamParamsE e
  | .construct _ _ fs => lamParamsFs fs
  | .lambda ps _ b => ps.map (·.1) ++ lamParamsB b

def lamParamsEs : List Expr → List String
  | [] => []
  | e :: es => lamParamsE e ++ lamParamsEs es

def lamParamsFs : List (String × Expr) → List String
  | [] => []
  | (_, e) :: fs => lamParamsE e ++ lamParamsFs fs

def lamParamsB : List Stmt → List String
  | [] => []
  | st :: rest => lamParamsS st ++ lamParamsB rest

def lamParamsS : Stmt → List String
  | .let_ _ _ e | .var_ _ _ e | .return_ e => lamParamsE e
  | .assign ts => lamParamsFs ts
  | .match_ sc _ arms d =>
    lamParamsE sc ++ lamParamsArms arms ++ (match d with | some b => lamParamsB b | none => [])
  | .if_ c t e => lamParamsE c ++ lamParamsB t ++ lamParamsB e
  | .loop b => lamParamsB b
  | .declare .. | .continue_ | .unreachable_ => []

def lamParamsArms : List Arm → List String
  | [] => []
  | .mk _ _ b :: arms => lamParamsB b ++ lamParamsArms arms
end

/-- The kinds of a declaration's parameters and result. -/
def sigOf (dec : FnDecl) : List Kind × Kind :=
  (dec.params.map fun pt => paramKindIn dec.body pt.1 pt.2, tyKind dec.ret)

/-- The kind of each variable of `d`: a lambda's parameter is `unbound` (`chkE` binds it in
the lambda's body), a parameter's from its type (`paramKind`), a local's from its first binding
(a fixed-width type's, or `solid` for a `let` of a value that is never `null`), else `any`. -/
def kindsOf (types : Std.HashMap Name TypeDecl) (d : FnDecl) : String → Kind :=
  let tab := kindsB types d.body (d.params.map fun pt => (pt.1, paramKindIn d.body pt.1 pt.2)) d.body
  let lps := lamParamsB d.body
  fun n => if lps.contains n then .unbound else (tab.lookup n).getD .any

/-- The tree `tf` is the declaration `d`: the same parameters, each of its type's kind,
types whose IR values are the host's at that kind (`tyKindOk`), and a body the check
accepts with the kinds `kindsOf d`. -/
def chkFn (cx : CCx) (tf : TFn) (d : FnDecl) : Bool :=
  let cx' := { cx with kind := kindsOf cx.types d, ret := tyKind d.ret }
  tf.decl.params.map (·.1) == d.params.map (·.1) &&
  d.params.all (fun (n, t) => kindsOf cx.types d n == paramKindIn d.body n t && tyKindOk t (paramKindIn d.body n t)) &&
  tyKindOk d.ret (tyKind d.ret) && chkB cx' tf.body d.body

end Leanto.Backend.TS.Check
