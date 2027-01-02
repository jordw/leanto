import Leanto.Backend.Ruby.RbPrint
import Leanto.Backend.Java.JavaOps
import Leanto.Backend.Java.JavaTree
import Leanto.Backend.Java.JavaAst
import Leanto.Backend.Links
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# A file of Java, as a tree

What an expression or a statement becomes is decided in JavaTree.lean, which the proofs are about; here its trees become ones of Java as it is
written (JavaAst.lean), with the types and the names that only Java needs, and with the classes. JavaFile.lean says what such a file means, and that is
compared with the trees that the proofs are about (JavaText.lean).

* `null` is `null`; an object of fields is a record;
* an object with a `tag` (`Shape.union`) is one of the records of a sealed interface, and a test of the
  tag is a test of the record; a constructor's name (`Shape.enum`) is an enum's constant;
* `{ ...e, f: v }` makes the record with every field;
* what other code passes in is checked: a record's fields when it is made, and a public method's
  arguments; a value that holds one of Lean's passes as it is.

`==` of two boxed numbers would compare objects, so one side is unboxed first (`wrText`).
-/
namespace Leanto.Backend.Java
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind Fact P freeName cap uncap camel labelOf arrOf paren pathKey use tracked says)
open Leanto.Backend.Ruby (snake held called)
open Check.Read (X S)

/-! ## Names -/

/-- What no method or variable is called: Java's words, `Object`'s methods, and the variables of checks. -/
def keywords : List String :=
  Ast.keywords ++ ["clone", "finalize", "getClass", "hashCode", "notify", "notifyAll", "toString", "wait", "hv", "each", "each2", "each3", "each4", "each5", "each6"]
/-- Every file has these imports, whether it names them or not. -/
def importsOf : List String := ["java.math.BigInteger", "java.util.List", "leanto.Rt"]
/-- Types that generated code uses. -/
def reservedTypes : List String := ["Rt", "BigInteger", "String", "Integer", "Long", "Boolean", "Object", "Record", "Enum", "Override"]
def upperName (s : String) : String := let s := cap (camel s); if s.front.isUpper then s else "X" ++ s
def typeName (s : String) : String := let s := upperName s; if reservedTypes.contains s || s == "List" then s ++ "_" else s
def safe (s : String) : String :=
  let s := uncap (camel s); let s := if s.front.isAlpha then s else "x" ++ s
  if keywords.contains s then s ++ "_" else s
def constant (s : String) : String := (snake s).toUpper

/-- The name of a number, and its value. -/
def number (i : Int) : String :=
  if i == 0 then "BigInteger.ZERO" else if i == 1 then "BigInteger.ONE" else if i == 2 then "BigInteger.TWO" else if i == 10 then "BigInteger.TEN"
  else if i < 0 then s!"NEG_{i.natAbs}" else s!"N_{i}"
def numberDecl (i : Int) : Ast.Item :=
  let n := i.natAbs
  let lit (long : Bool) : Ast.E := if i < 0 then .un "-" (.int n long) else .int n long
  .field [] "private static final" (.name "BigInteger") (number i) (some
    (if n < 2 ^ 63 then .call (.id "BigInteger.valueOf") [lit (2 ^ 31 ≤ n)] else .new "BigInteger" false [.str (toString i)]))

/-- The record of constructor `k` of a type that has several. -/
def ctorName (base k : String) : String := let n := upperName k; if base == n || base.endsWith ("." ++ n) || reservedTypes.contains n then n ++ "Value" else n
def classOf (d : Data) (k : String) : String := s!"{d.base}.{ctorName d.base k}"

/-- What a type that has parameters is given for them, by its label. -/
abbrev Args := List (String × List Ast.Ty)
/-- The Java of a type; `box`: as an object. -/
partial def typeIn (types : List (String × Data)) (args : Args) (box : Bool) (t : Ty) : Ast.Ty :=
  let fn (n : String) (as : List Ty) : Ast.Ty := .app s!"java.util.function.{n}" (as.map (typeIn types args true))
  match t with
  | .nat | .int => .name "BigInteger" | .str => .name "String"
  | .char => .name (if box then "Integer" else "int") | .u _ => .name (if box then "Long" else "long")
  | .arr t => .app "Rt.Array" [typeIn types args true t]
  | t@(.fn ..) =>
    match t.uncurry with
    | ([a], r) => fn "Function" [a, r]
    | ([a, b], r) => fn "BiFunction" [a, b, r]
    | _ => .name "Object"
  | .data l => if l == "Bool" then .name (if box then "Boolean" else "boolean") else
    match types.lookup l with
    | none => .name "Object"
    | some d => match d.shape, d.ctors with
      | .opt, [_, (_, [(_, t)])] => typeIn types args true t
      | _, _ => .app d.base ((args.lookup l).getD [])

/-- `t` is an option of what Java holds without an object. -/
def optional (c : Go.Ctx) (t : Ty) : Bool :=
  let h := held c t
  h != t && (match h with | .char | .u _ => true | h => h == boolTy)

/-! ## The tree with what only Java says

The proofs are about trees without types (JavaTree.lean), and Java needs some: a cast says a class's arguments, and `new` whether it
has any. The same functions write the tree for both. For Java a class is `base|type's label|constructor` in it, a variable is declared
as what it is, and a part of an object is `.mem`. -/

def forText (l : String) (d : Data) : Data := { d with base := d.base ++ "|" ++ l }
/-- The class that `c` is. -/
def baseOf (c : String) : String := match c.splitOn "|" with | [b, _, k] => s!"{b}.{ctorName b k}" | b :: _ => b | [] => c
/-- What the trees say of a type: the types that they declare, and the classes' arguments. -/
structure Types where
  named : List (String × Ast.Ty) := []
  args : Args := []
def Types.of (T : Types) (c : String) : Ast.Ty := match c.splitOn "|" with
  | _ :: l :: _ => .app (baseOf c) ((T.args.lookup l).getD []) | _ => (T.named.lookup c).getD (.name c)
/-- Whether `new` is to find out the arguments. -/
def Types.diamond (T : Types) (c : String) : Bool := match c.splitOn "|" with | _ :: l :: _ => !((T.args.lookup l).getD []).isEmpty | _ => true
/-- A name for a value where it is of the class. -/
def valueName (c : String) : String := safe (((c.splitOn "|").getLast?).getD c)
/-- `types`: with their names; `objs`: whether a field is declared as one of its type's parameters, whose values are objects. -/
def wrText (types : List (String × Data)) (args : Args) (objs : String → String → Bool) : Dyn.Tree.Wr :=
  let c' : Go.Ctx := { types, sigs := [], fns := [] }
  let wr := Tree.wr
  -- `x` may be an object that holds a number
  let boxed (t : Ty) : X → Bool | .mem .. | .idx .. => true | .id _ => optional c' t | _ => false
  let chr (t : Ty) : X → X | .int n "" => if t == .char then .chr n else .int n "" | x => x
  { wr with
    enum := fun d s => .sym (((d.base.splitOn "|").headD "") ++ "." ++ s)
    nth := fun x i => .mem x (if i = 0 then "first" else "second")
    part := fun c t d e x f =>
      let one := (d.ctors.findSome? (·.2.lookup f)).getD t
      let obj := d.kind != .user || optional c' one || (match t with | .data l => objs l f | _ => false)
      match wr.part c t d e x f with | .call x [] => if obj then x else .call x [] | x => x
    copy := fun c d ts x new => .new d.base (ts.map fun (f, _) => (new.lookup f).getD (.mem x (c.field f)))
    cmp := fun o no t u x y =>
      let x' := if o == .eq && boxed t x && boxed u y then .cast (typeIn types args false (held c' t)).text x else chr t x
      (wr.cmp o no t u x y).map fun | .bin o _ _ => .bin o x' (chr u y) | x => x }
def howText (types : List (String × Data)) (args : Args) : Dyn.Tree.How := { Tree.how with given := fun _ x => x, typed := some fun t => (typeIn types args false t).text }

/-! ## Expressions -/

/-- Names that no variable has: those of Java, and of the methods. -/
def notVars (fns : List String) : List String := keywords ++ fns
/-- Values that are known to be of a class, and their names as such. -/
abbrev Named := List (String × X × String)
/-- The variable that `x` is a part of, if it is one. -/
def root : X → Option String | .id x => some x | .mem e _ | .call (.mem e _) [] | .cast _ e => root e | _ => none
/-- What is still known where these have other values. -/
def Named.past (N : Named) (xs : List String) : Named := N.filter fun (_, x, _) => !xs.any (some · == root x)

/-- An expression of the tree, as Java has it. -/
partial def expr (T : Types) (N : Named) (e : X) : P Ast.E := do
  let num (i : Int) : P Ast.E := do
    if ![0, 1, 2, 10].contains i then use s!"#{i}"
    return .id (number i)
  match e with
  | .id x => return .id x
  | .sym s => return .id s
  | .str s => return .str s
  | .int n "B" => num n
  | .un "-" (.int n "B") => num (-n)
  | .int n s => return .int n (s == "L")
  | .chr n => return if 32 ≤ n && n < 127 then .chr (Char.ofNat n) else .int n
  | .isNull e => return .bin "==" (← expr T N e) (.id "null")
  | .un "!" (.isNull e) => return .bin "!=" (← expr T N e) (.id "null")
  | .un o e => return .un o (← expr T N e)
  | .bin o a b => return .bin o (← expr T N a) (← expr T N b)
  | .cond q a b => return .cond (← expr T N q) (← expr T N a) (← expr T N b)
  -- (Java does this without saying so)
  | .cast "there" e => expr T N e
  | .cast c e => do
    if let some (_, _, y) := N.find? fun (c', x, _) => c' == c && Check.Read.sameX x e then use y; return .id y
    return .cast (T.of c) (← expr T N e)
  | .isA e [c] _ => return .is (← expr T N e) (T.of c) none
  | .mem e "size()" => return .call (.id "BigInteger.valueOf") [.call (.mem (← expr T N e) "size") []]
  | .mem e f => return .call (.mem (← expr T N e) f) []
  | .idx e i => return .call (.mem (← expr T N e) "get") [← match i with | .int n _ => pure (.int n) | i => do pure (.call (.mem (← expr T N i) "intValue") [])]
  | .new c es => return .new (baseOf c) (T.diamond c) (← es.mapM (expr T N))
  | .obj "lambda" [(y, q)] => return .lambda y (← expr T N q)
  | .call (.id f) es => return .call (.id f) (← es.mapM (expr T N))
  | .call (.mem e f) es => return .call (.mem (← expr T N e) f) (← es.mapM (expr T N))
  | _ => throw "an expression that has no Java"

/-! ## Statements -/

/-- `q` as a test of which class a value is of that has a name, and whether it is the opposite. -/
def classTest : X → Option (X × String × Bool)
  | .isA e [c] _ => if (root e).isSome then some (e, c, true) else none
  | .un "!" (.isA e [c] _) => if (root e).isSome then some (e, c, false) else none
  | _ => none
/-- A name for a value where it is of class `c`: no variable's. -/
def fresh (c : String) : P String := do
  let y := freeName (← get).temps (valueName c)
  modify fun s => { s with temps := y :: s.temps }
  return y
/-- Whether nothing after these is reached. -/
partial def leaves (ss : List S) : Bool := match ss.getLast? with
  | some (.ret _) | some .cont => true | some (.ifS _ a b) => leaves a && leaves b | some (.block b) => leaves b
  | some (.switch _ cs d) => cs.all (fun c => leaves c.2.2) && d.all leaves | _ => false
/-- The variables that statements give a value. -/
partial def given (ss : List S) : List String := ss.flatMap fun
  | .set x _ => [x] | .block b | .loop b => given b | .ifS _ a b => given a ++ given b
  | .switch _ cs d => cs.flatMap (given ·.2.2) ++ given (d.getD []) | _ => []

/-- Statements of the tree, as Java has them. -/
partial def stmts (T : Types) (N : Named) : List S → P (List Ast.S)
  | [] => return []
  | .decl y t e :: rest => return .decl y (T.of t) (← e.mapM (expr T N)) :: (← stmts T N rest)
  | .set y e :: rest => return .set (.id y) (← expr T N e) :: (← stmts T (N.past [y]) rest)
  | .ret e :: _ => return [.ret (← expr T N e)]
  | .cont :: _ => return [.cont]
  | .block b :: rest => return .block (← stmts T N b) :: (← stmts T (N.past (given b)) rest)
  | .loop b :: rest => return .whileS (.id "true") (← stmts T (N.past (given b)) b) :: (← stmts T (N.past (given b)) rest)
  | .ifS q a b :: rest => do
    let after (N : Named) (b : List S) : P (List Ast.S) := stmts T (N.past (given b)) rest
    -- what the test says is so in what follows, if that is reached from it alone
    let on := b.isEmpty && leaves a
    match classTest q with
    | none =>
      let q ← expr T N q
      let a' ← stmts T N a; let b' ← stmts T N b
      return .ifS q a' b' :: (← after N (if on then [] else a ++ b))
    | some (e, c, yes) =>
      let y ← fresh c
      let named := (c, e, y) :: N
      let test (used : Bool) : P Ast.E := return .is (← expr T N e) (T.of c) (if used then some y else none)
      if yes then
        let (a', u) ← tracked y (stmts T named a)
        let b' ← stmts T N b
        return .ifS (← test u) a' b' :: (← after N (if on then [] else a ++ b))
      let a' ← stmts T N a
      let (b', u) ← tracked y (stmts T named (if on then rest else b))
      let q := Ast.E.un "!" (← test u)
      if on then return .ifS q a' [] :: b'
      return .ifS q a' b' :: (← after N (a ++ b))
  | .switch e cs d :: rest => do
    let d' ← d.mapM (stmts T N)
    let more ← stmts T (N.past (given (d.getD []) ++ cs.flatMap (given ·.2.2))) rest
    -- another case may use the same names
    let before := (← get).temps
    let arms ← cs.mapM fun (ls, _, b) => match ls with
      | [.cls c] => do
        let y ← fresh c
        let ls ← stmts T ((c, match e with | .cast _ e => e | e => e, y) :: N) b
        modify ({ · with temps := before })
        return (Ast.Case.type (T.of c) y, ls)
      -- (by its name alone)
      | ls => do return (.consts (← ls.mapM fun | .sym s => pure ((s.splitOn ".").getLastD "") | _ => throw "a case that has no Java"), ← stmts T N b)
    return .switch (← expr T N e) arms d' :: more
  | _ => throw "a statement that has no Java"

def localsOf := Dyn.Layout.localsOf Tree.how safe

/-! ## Classes -/

/-- The module's class, the names that a record inside an interface hides, and how the file names what is in others. -/
structure Names where
  outer : String
  hidden : List String
  links : Links := {}
/-- A user's type, as the file calls it: with `core`, that which the methods have among themselves. -/
def userName (m : Names) (c : Name) (core : Bool) : MetaM String := do
  let n := typeName ((← TypeParams.calledAs) c).getString!
  let n := n ++ if core then "Core" else ""
  return if (m.links.types.lookup c).isSome then m.links.named c n else if m.hidden.contains n then s!"{m.outer}.{n}" else n

/-- What a box holds. -/
def boxOf (t : Ast.Ty) : Ast.Ty := .app "Rt.Some" [t]
/-- The types that are the same inside and outside. -/
def plainType (box : Bool) (c : Name) : Option Ast.Ty := match c with
  | ``Nat | ``Int => some (.name "BigInteger")
  | ``UInt64 | ``UInt8 | ``UInt16 | ``UInt32 => some (.name (if box then "Long" else "long"))
  | ``Char => some (.name (if box then "Integer" else "int"))
  | ``String => some (.name "String")
  | ``Bool => some (.name (if box then "Boolean" else "boolean"))
  | _ => none
def fnType (as : List Ast.Ty) (r : Ast.Ty) : MetaM Ast.Ty := match as with
  | [_] => return .app "java.util.function.Function" (as ++ [r])
  | [_, _] => return .app "java.util.function.BiFunction" (as ++ [r])
  | _ => throwError "a callback takes one or two arguments"

partial def javaType (m : Names) (box : Bool) (t : Expr) (mirrors : List Name := []) : MetaM Ast.Ty := do
  let t ← whnfR (noId t)
  if t.isForall then
    return ← forallTelescope t fun xs b => do fnType (← xs.toList.mapM fun x => do javaType m true (← inferType x) mirrors) (← javaType m true b mirrors)
  let args := t.getAppArgs
  let of (n : String) (as : Array Expr) : MetaM Ast.Ty := return .app n (← as.toList.mapM fun a => javaType m true a mirrors)
  if let some p := t.getAppFn.constName?.bind (plainType box) then return p
  match t.getAppFn.constName? with
  | some ``List => of "Rt.List" #[args[0]!]
  | some ``Array => of "Rt.Array" #[args[0]!]
  | some ``Option => if ← nullable args[0]! then of "Rt.Some" #[args[0]!] else TypeParams.contentOf .plain .name (javaType m true · mirrors) boxOf args[0]!
  | some ``Prod => of "Rt.Pair" #[args[0]!, args[1]!]
  | some ``Map => of "Rt.Map" #[args[0]!, args[1]!]
  | some ``Set => of "Rt.Set" #[args[0]!]
  | some c => return .app (← userName m c (mirrors.contains c)) (← TypeParams.argsOf .plain .name (javaType m true · mirrors) boxOf t)
  | none =>
    if let .fvar x := t then return .name (← TypeParams.name .plain x)
    throwError "no Java type for{indentExpr t}"

/-- The type, and what its parameters are given. -/
def dataOf (m : Names) (t : TyInfo) (s : Shape) (mirrors : List Name := []) : MetaM (Data × List Ast.Ty) := do
  let e ← whnfR (noId t.lean)
  let kind : Kind := match e.getAppFn.constName? with
    | some ``List => .list | some ``Map => .map | some ``Set => .set | some ``Option => .opt | some ``Prod => .pair | _ => .user
  if kind == .opt then return ({ kind, shape := s, base := "Rt.Some", args := "", ctors := t.ctors }, [← javaType m true e.appArg! mirrors])
  let .app base as ← javaType m true e mirrors | throwError "no class for{indentExpr e}"
  return ({ kind, shape := s, base, args := "", ctors := t.ctors }, as)

/-- What is so if a value isn't what it should be: one of these. -/
abbrev Bad := List Ast.E
def Bad.any (b : Bad) : Ast.E := match b with | [] => .id "false" | e :: es => es.foldl (.bin "||") e
def isNull (x : Ast.E) : Ast.E := .bin "==" x (.id "null")
/-- What the types of a program are in Java. -/
structure Known where
  types : List (String × Data)
  args : Args
/-- `x.f()` -/
def field (x : Ast.E) (f : String) : Ast.E := .call (.mem x f) []
/-- When `x` is not a `t`, and what a `t` is, in words; none if every Java value is one. `deep`: what is in a list or an array is checked too, and those
fields of an object that no constructor has checked (Dyn/Inside.lean). `box`: `x` is an object. `k`: lambdas around. -/
partial def check (K : Known) (deep box : Bool) (k : Nat) (x : Ast.E) (t : Ty) : Option (Bad × String) := do
  let types := K.types
  let v := if k == 0 then "each" else s!"each{k + 1}"
  let inside : Known := { K with types := Dyn.Tree.inArray types }
  let rt (f : String) (es : List Ast.E) : Bad := [.call (.id ("Rt." ++ f)) es]
  let fn (t : Ty) : Option (Ast.E × String) := (check inside deep true (k + 1) (.id v) t).map fun (b, w) => (.lambda v b.any, w)
  let missing : Bad := [isNull x]
  match t with
  | .fn .. => some (missing, "a function")
  | .nat => some (rt "badNat" [x], "a number, not negative")
  | .int => some (missing, "a number")
  | .str => some (rt "badString" [x], "a string without half surrogate pairs")
  | .char => some (rt "badChar" [x], "a character")
  | .u 64 => if box then some (missing, "a long") else none
  | .u w => some ((if box then missing else []) ++ [.bin "!=" (.bin "&" x (.un "~" (.int (2 ^ w - 1) true))) (.int 0)], s!"a number of {w} bits, not negative")
  | .arr t => match (if deep then fn t else none) with
    | some (f, w) => some (rt "badArray" [x, f], s!"an array of: {w}")
    | none => some (missing, "an array")
  | .data l =>
    if l == "Bool" then (if box then some (missing, "a boolean") else none) else
    let d ← types.lookup l
    let of (k : String) : Ast.Ty := .app (if k.isEmpty then d.base else classOf d k) ((K.args.lookup l).getD [])
    match d.kind, d.shape, d.ctors with
    | .list, _, [_, (_, (_, t) :: _)] => if deep then let (f, w) ← fn t; some (rt "badList" [x, f], s!"a list of: {w}") else none
    | .map, _, [_, (_, fs)] =>
      if !deep then none else do
      let of (f : String) := (fs.lookup f).bind fun t => check inside deep true (k + 1) (field (.id v) (safe f)) t
      let (a, _) ← of "size"; let (b, wk) ← of "key"
      -- (there is a value that every Java value is one of: an option of a class)
      let (c, wv) := match of "val" with | some (c, w) => ([c], s!"; each value {w}") | none => ([], "")
      some (rt "badMap" [x, .lambda v (Bad.any ((a :: b :: c).map Bad.any)), .str d.mark], s!"a map, each key {wk}{wv}")
    | _, .opt, [_, (_, [(_, t)])] =>
      let (b, w) ← check K deep true k x t
      if b == missing then none else
      some ([.bin "&&" (.bin "!=" x (.id "null")) (Bad.any (if b.head? == missing.head? then b.drop 1 else b))], s!"{w}, or null")
    | .opt, .nul, [_, (_, [(f, t)])] =>
      let (b, w) ← check K deep true k (field x (safe f)) t; some ([.bin "&&" (.bin "!=" x (.id "null")) b.any], s!"{d.base}, or null; {safe f}: {w}")
    | _, .nul, _ => none
    | _, .pair, [(_, [(_, a), (_, b)])] =>
      let parts := [(a, "first"), (b, "second")].filterMap fun (t, f) => check K deep true k (field x f) t
      some (missing ++ parts.map (·.1.any), s!"a pair of: {"; ".intercalate (parts.map (·.2))}")
    | _, _, _ =>
      let fields (x : Ast.E) (fs : List (String × Ty)) : List (String × (Bad × String)) := if !deep || !(d.shape == Shape.struct || d.shape == Shape.union) then [] else
        (fs.filter (d.inside.contains ·.1)).filterMap fun (f, t) => (check K deep true k (field x (safe f)) t).map (f, ·)
      let parts : List (String × List (String × (Bad × String))) := d.ctors.map fun (c, fs) => (c, if d.shape == Shape.union then fields (.cast (of c) x) fs else fields x fs)
      let qs := parts.flatMap fun (c, ps) => if d.shape != Shape.union then ps.map (·.2.1.any) else
        if ps.isEmpty then [] else [Ast.E.bin "&&" (.is x (of c) none) (Bad.any (ps.map (·.2.1.any)))]
      if qs.isEmpty then some (missing, d.base) else
        some (missing ++ qs, s!"{d.base}; {"; ".intercalate ((parts.flatMap (·.2)).map fun (f, _, w) => s!"{safe f}: {w}")}")

def refused (place what : String) (x : Ast.E) : List Ast.S := [.throw (.call (.id "Rt.refused") [.str place, .str what, x])]
def refuse (place x : String) (c : Bad × String) : Ast.S := .ifS c.1.any (refused place c.2 (.id x)) []

/-! ## Host-shaped boundaries (see Backend/Boundary.lean) -/

partial def javaHostType (m : Names) (box : Bool) (mirrors : List Name) (t : Expr) : MetaM Ast.Ty := do
  let t ← whnfR (noId t)
  if t.isForall then
    return ← forallTelescope t fun xs b => do fnType (← xs.toList.mapM fun x => do javaHostType m true mirrors (← inferType x)) (← javaHostType m true mirrors b)
  let args := t.getAppArgs
  let of (n : String) (as : Array Expr) : MetaM Ast.Ty := return .app n (← as.toList.mapM (javaHostType m true mirrors))
  if let some p := t.getAppFn.constName?.bind (plainType box) then return p
  match t.getAppFn.constName? with
  | some ``List => of "List" #[args[0]!]
  | some ``Array => of "List" #[args[0]!]
  | some ``Option => TypeParams.contentOf .plain .name (javaHostType m true mirrors) id args[0]!
  | some ``Prod => of "Rt.Pair" #[args[0]!, args[1]!]
  | some ``Map | some ``Set => javaType m box t mirrors
  | some c => return .app (← userName m c false) (← TypeParams.argsOf .plain .name (javaHostType m true mirrors) boxOf t TypeParams.hostNull)
  | none => javaType m box t mirrors

/-- The Java declaration of a user's type. -/
def declType (m : Names) (st : St) (K : Known) (deep : Bool) (c : Name) (mirrors : List Name := []) : MetaM (List Ast.Item) := do
  let calledAs ← TypeParams.calledAs
  let data := K.types
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  let some ti := st.types.find? (·.lean.isAppOf c) | return []
  let params ← TypeParams.params .plain c iv
  let n := typeName (calledAs c).getString! ++ (if mirrors.contains c then "Core" else "")
  -- a type with parameters is written once: a field is checked if every use of the type asks the same, here and in the files that import it
  let all := st.types.toList.filter (·.lean.isAppOf c)
  let open_ ← Dyn.Tree.ofParams c
  -- the types that a cast from `Object` to is checked by Java, so that a check can ask it
  let castable (t : Ty) : Bool := match t with
    | .nat | .int | .str | .char | .u _ => true
    | .data l => l == "Bool" || (data.lookup l).any fun d => d.kind == .user && d.shape == .struct && ((K.args.lookup l).getD []).isEmpty
    | _ => false
  let cast (t : Ty) (x : String) : Ast.E := .cast (typeIn data K.args true t) (.cast (.name "Object") (.id x))
  let usesSay ← Dyn.Tree.usesSay c
  -- (of a type that isn't made of itself, a function asks about the elements, whose type is for each use to say)
  let again ← Dyn.Tree.usesSay.again c
  let checked (k i : Nat) (f : String) (ty : Ast.Ty) : Option (Bad × String) :=
    if usesSay k i then none else
    let deep := deep && !open_ k i
    -- the check of the field as a use of the type has it
    let plain (t : Ty) : Option (Bad × String) :=
      -- a field of one of the type's parameters, or a pair with one in it, is what the uses say it is
      let q := check K deep false 0 (.id f) t
      let isParam := ty matches .app _ [] && params.contains ty.text
      let rec mentions : Ast.Ty → Bool | .app c as => params.contains c || as.attach.any fun ⟨a, _⟩ => mentions a | _ => false
      let isPair (l : String) := (data.lookup l).any (·.shape == .pair)
      let pairs : Bool := match t with
        | .data l => isPair l || (match data.lookup l with | some { shape := .opt, ctors := [_, (_, [(_, .data u)])], .. } => isPair u | _ => false)
        | _ => false
      if (isParam || (mentions ty && pairs)) && q.any (·.1 != [isNull (.id f)]) then
        -- (a sum has no cast that the proofs know: `JavaHost.classed`)
        let sum : Bool := match t with | .data l => (data.lookup l).any fun d => d.kind == .user && d.shape == .union | _ => false
        if sum then none else check K deep false 0 (cast t f) t
      else q
    -- the same, asking also what only a cast or a walk of an array's elements can tell
    let closer (t : Ty) : Option (Bad × String) :=
      if !open_ k i then
        if params.contains ty.text && castable t then (check K deep true 0 (cast t f) t).orElse fun _ => plain t else plain t
      else match t with
        -- where the field's type is made of the type's parameters, only the elements of an array are asked about, each as what
        -- it is said to be
        | .arr u =>
          if !castable u || !again then plain t else
          match check K true true 1 (cast u "each") u with
          | some (b, w) => some ([.call (.id "Rt.badArray") [.id f, .lambda "each" b.any]], s!"an array of: {w}")
          | none => plain t
        | _ => plain t
    -- one check for all the uses, or none
    let agreed (of : Ty → Option (Bad × String)) : Option (Bad × String) :=
      let cs := all.map fun t => do
        let (_, fs) ← t.ctors[k]?; let (_, t) ← fs[i]?
        of t
      match cs with | a :: r => if r.all (· == a) then a else none | [] => none
    (agreed closer).orElse fun _ => agreed plain
  let body (k : Nat) (n shown mods : String) (doc : List String) (of : List Ast.Ty) (cn : Name) : MetaM Ast.Item := do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let ts ← (← Leanto.Frontend.dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do javaType m false (← inferType y) mirrors
      let fs := (((ti.ctors[k]?.map (·.2)).getD []).map (·.1)).map safe
      distinct n fs
      let cs := (fs.zip ts).zipIdx.filterMap fun ((f, ty), i) => (checked k i f ty).map (refuse s!"{shown}.{f}" f)
      -- a cast to a type that has arguments is one that javac cannot check
      let rec unchecked : Ast.E → Bool
        | .cast (.app _ (_ :: _)) (.cast (.name "Object") _) => true
        | .cast _ e | .un _ e | .mem e _ | .lambda _ e | .is e _ _ => unchecked e
        | .bin _ a b => unchecked a || unchecked b
        | .call f es => unchecked f || es.attach.any fun ⟨e, _⟩ => unchecked e
        | _ => false
      let quiet := if cs.any (fun | .ifS q _ _ => unchecked q | _ => false) then ["@SuppressWarnings(\"unchecked\")"] else []
      return .record doc mods n params (fs.zip ts) of (if cs.isEmpty then [] else [.ctor quiet "public" n none cs])
  let doc ← docOf c
  match shapeOf ti with
  | .enum => return [.enum doc n (ti.ctors.map (constant ·.1))]
  | .struct => return [← body 0 n n "public record" doc [] iv.ctors.head!]
  | _ =>
    let cs := ti.ctors.map fun (k, _) => ctorName n k
    distinct n cs
    return [.union doc n params (← (iv.ctors.zip cs).zipIdx.mapM fun ((cn, k), i) => body i k s!"{n}.{k}" "record" [] [.app n (params.map .name)] cn)]

/-- The module's file, and each exported function's public name. `Gen`'s schema uses the same list. `look` sees each method, without the checks of
what other code passes in. -/
def moduleText (st : St) (roots : List Name) (outer : String) (package : String := "gen") (look : Check.World → String → JFn → Ast.Method → MetaM Unit := fun _ _ _ _ => pure ())
    (L : Links := {}) : MetaM (Ast.File × List (String × String × List String)) := do
  let calledAs ← TypeParams.calledAs
  -- Except is not mirrored: its generic records hold host values as well as core ones
  let plan ← plan st roots "Java" (cfgOf st) (generic := (· != ``Except))
  let mirrorNamesB := plan.mirrorNames; let wrappedB := plan.wrapped; let cfg := plan.cfg; let js := plan.js
  let types ← usedTypes st
  -- (a type with a host twin prints as `<Name>Core`, its twin as `<Name>`)
  let named := (types.toList.filter (!st.twinTypes.contains ·)).map fun c => (c, typeName (calledAs c).getString!)
  if let some (c, _) := named.find? (·.2 == outer) then
    throwError "{c} would be called {outer} in the generated code, as the class that it is in: rename it, or the module"
  distinctTypes (named.map fun (c, n) => (c, [n]))
  let mut hidden := []
  for c in types do
    if let some ti := st.types.find? (·.lean.isAppOf c) then
      if shapeOf ti == .union then hidden := hidden ++ ti.ctors.map fun (k, _) => ctorName (typeName (calledAs c).getString!) k
  if hidden.any reservedTypes.contains then throwError "a constructor is called as one of {reservedTypes}"
  let m : Names := ⟨outer, hidden, L⟩
  let given ← st.types.toList.zip cfg.D |>.mapM fun (t, (l, d)) => return (l, ← dataOf m t d.shape mirrorNamesB)
  let args : Args := given.map fun (l, _, as) => (l, as)
  let (made, data, deep) ← Dyn.Tree.lookInside st (given.map fun (l, d, _) => (l, d))
  let ds ← types.toList.mapM fun c => do declType m st ⟨made, args⟩ (deep c) c mirrorNamesB
  let isRoot := isRoot st roots
  -- (a package's name is hidden by a variable of that name)
  let others := (L.fns.map (·.2) ++ L.types.map (·.2)).map fun n => (n.splitOn ".").headD ""
  let mut fns : List (String × String) := []
  for f in st.fns.toList.filter isRoot ++ st.fns.toList.filter (!isRoot ·) do
    fns := fns ++ [(f.name, (L.fns.lookup f.name).getD (freeName (keywords ++ fns.map (·.2)) (safe f.name)))]
  let calls := js.flatMap fun (_, fn) => fn.body.flatMap called
  let pubB := (st.fns.toList.filter fun f => wrappedB.contains f.name).foldl (fun acc f =>
    let want := (fns.lookup f.name).getD (safe f.name)
    acc ++ [(f.name, freeName (keywords ++ (fns.filter (·.1 != f.name)).map (·.2) ++ acc.map (·.2)) want)]) []
  let pubPlain := (st.fns.toList.filter fun f => isRoot f && !wrappedB.contains f.name).map fun f => (f.name, (fns.lookup f.name).get!)
  let pub := (st.fns.toList.filter isRoot).map fun f => (f.name, ((pubB.lookup f.name) <|> (fns.lookup f.name)).get!)
  let shared := pubPlain.filter fun (f, _) => calls.contains f
  fns := fns.map fun (f, n) => if (shared.lookup f).isSome || wrappedB.contains f then (f, freeName (keywords ++ fns.map (·.2)) (n ++ "Unchecked")) else (f, n)
  let mut out : List Ast.Method := []
  let mut numbers : List String := []
  let types' := ("Bool", ({ kind := .bool, shape := .bool, base := "boolean", args := "", ctors := boolDef.ctors } : Data)) :: data
  let K : Known := ⟨types', args⟩
  let world : Check.World := { types := types', sigs := cfg.S, fns, field := safe }
  let typesT := (Dyn.Tree.optional types').map fun (l, d) => (l, forText l d)
  let ofParam ← st.types.toList.mapM fun t => do
    let whole ← match t.lean.getAppFn.constName? with | some c => Dyn.Tree.ofParams c true | none => pure fun _ _ => false
    return (t.label, t.ctors.zipIdx.flatMap fun ((_, fs), k) => fs.zipIdx.filterMap fun ((f, _), i) => if whole k i then some f else none)
  let objs (l f : String) : Bool := (ofParam.lookup l).any (·.contains f)
  let cx : Dyn.Tree.Cx := { types := .of typesT, sigs := .of cfg.S, fns := .of fns, field := safe, variant := ("|" ++ ·), word := constant, free := fun _ x => x }
  let used := notVars ((fns ++ pub).map (·.2) ++ others)
  for (f, (_, fn)) in (st.fns.toList.zip js).filter (fun (f, _) => !st.omitFns.contains f.name) do
    let some (ts, r) := cfg.S.lookup f.name | throwError f.name
    -- the public signature: with a host twin, the twin's (a top-level array a `java.util.List`,
    -- an array inside another type the runtime's `Rt.Array`, which is one)
    let twinF := (st.twins.lookup f.name).bind fun tw => st.fns.toList.find? (·.name == tw)
    let sigH ← match twinF with
      | some tf => lambdaTelescope tf.lean fun xs b => do
        let top (t : Expr) : MetaM Ast.Ty := do
          let t ← whnfR t
          if t.isAppOfArity ``Array 1 then return .app "List" [← javaType m true t.appArg! mirrorNamesB]
          javaType m false t mirrorNamesB
        return (← xs.toList.mapM fun x => do top (← inferType x), ← top (← inferType b))
      | none => lambdaTelescope f.lean fun xs b => do
        let ps ← xs.toList.mapM fun x => do javaHostType m false mirrorNamesB (← inferType x)
        return (ps, ← javaHostType m false mirrorNamesB (← inferType b))
    let some n := fns.lookup f.name | throwError f.name
    -- (the tree that the proofs are about, with what Java says of types)
    let vars := localsOf typesT cx used fn ts
    let some tree := Dyn.Tree.fn (wrText types' args objs) (howText types' args) 1000 { cx with free := Dyn.Tree.naming .empty vars } n fn ts r | throwError "{f.name}: leanto has no Java for a part of it"
    let T : Types := { args, named := vars.map fun (_, _, t) => let j := typeIn types' args false t; (j.text, j) }
    let shownN := (pub.lookup f.name).getD ""
    let ps := tree.params.map (·.1)
    let ofName (n : String) (es : List String) : Ast.E := .call (.id n) (es.map .id)
    let method (vis n : String) (body : List Ast.S) : Ast.Method :=
      { mods := vis ++ " static", gives := typeIn types' args false r, name := n, params := (ps.zip ts).map fun (p, t) => (p, typeIn types' args false t), body }
    let checks := (ps.zip ts).filterMap fun (p, t) => (check K true false 0 (.id p) t).map (refuse s!"{shownN}: {p}" p)
    let (body, s) ← match (stmts T [] tree.body).run { temps := (vars.map (·.2.1)).reverse ++ used } with
      | .ok r => pure r | .error e => throwError "{f.name}: {e}"
    let (front, core) ← match shared.lookup f.name with
      | some shownAs => pure ([method "public" shownAs (checks ++ [.ret (ofName n ps)])], method "public" n body)
      | none =>
        if wrappedB.contains f.name then
          -- the wrapper calls the host twin (proved, over arrays): a list argument is copied into an array (`Rt.Array.copyOf`, none for
          -- one already) and checked as the twin's, and the twin's array result is a `java.util.List` as it is
          let some (twN, twTs) := (st.twins.lookup f.name).bind fun tw => return (← fns.lookup tw, (← st.fns.toList.find? (·.name == tw)).sig.1) | throwError f.name
          -- each argument, what it is called then, and its twin's type
          let arr := (ps.zip twTs).map fun (p, t) => (p, if t matches .arr _ then p ++ "_" else p, t)
          let copies := arr.flatMap fun (p, q, t) => if p == q then [] else
            [Ast.S.ifS (isNull (.id p)) (refused s!"{shownN}: {p}" "a value, not null" (.id p)) [], .decl q (typeIn types' args false t) (some (ofName "Rt.Array.copyOf" [p]))]
          let checks := arr.filterMap fun (p, q, t) => (check K true false 0 (.id q) t).map (refuse s!"{shownN}: {p}" q)
          pure ([{ mods := "public static", gives := sigH.2, name := (pubB.lookup f.name).getD n, params := ps.zip sigH.1, body := copies ++ checks ++ [.ret (ofName twN (arr.map (·.2.1)))] }], method "public" n body)
        else pure ([], method (if isRoot f then "public" else "private") n body)
    look world f.name fn core
    let doc ← fnDoc st roots f
    out := out ++ match front with
      | front :: _ => [{ front with doc }, core]
      | [] => [{ core with doc, body := (if isRoot f then checks else []) ++ core.body }]
    numbers := numbers ++ (s.used.filter (·.startsWith "#")).map (·.drop 1 |>.toString)
  let ns := (numbers.eraseDups.filterMap String.toInt?).mergeSort (· ≤ ·)
  let has := ns.map numberDecl ++ [.ctor [] "private" outer (some []) []] ++ ds.flatten ++ out.map .method
  return ({ note := ["Generated by leanto. Do not edit."], package, imports := importsOf, name := outer, has },
    pub.map fun (n, p) => (n, p, List.replicate (((st.fns.toList.find? (·.name == n)).map (·.sig.1.length)).getD 0) "value"))

open Elab Command in
/-- `#small_java "File.java" f g`: prove `f`, `g` and what they call, Lean to Java, and write the Java. -/
elab "#small_java " file:str ids:ident+ : command => liftTermElabM <| (withTheReader Core.Context ({ · with maxHeartbeats := 2000000 * 1000 }) : TermElabM Unit → TermElabM Unit) do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let base := roots.head! ++ `javaModule
  let (st, all) ← HostTwin.translateWith base roots true
  let path : System.FilePath := file.getString
  let (text, _) ← moduleText st roots (path.fileStem.getD "Generated")
  proveAll base st false
  let thms ← proveLang ``javaLang ``javaOK `java (cfgOf st) base st all
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path text.text
  logInfo m!"proved from Lean to Java, {st.fns.size} functions: {thms}"

end Leanto.Backend.Java
