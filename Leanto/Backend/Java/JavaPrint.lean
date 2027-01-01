import Leanto.Backend.Ruby.RbPrint
import Leanto.Backend.Java.JavaOps
import Leanto.Backend.Java.JavaTree
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# Trees of Java to text, and classes

What an expression or a statement becomes is decided in JavaTree.lean, which the proofs are about; here its trees are laid out as text.
gen reads the text back and has it compared with the tree (JavaText.lean).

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
open Leanto.Backend.Ruby (snake held called inner)
open Leanto.Backend.Dyn.Layout (lines)
open Check.Read (X S)

/-! ## Names -/

def keywords : List String :=
  ["abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class", "const", "continue", "default", "do", "double",
   "else", "enum", "extends", "final", "finally", "float", "for", "goto", "if", "implements", "import", "instanceof", "int", "interface",
   "long", "native", "new", "package", "private", "protected", "public", "return", "short", "static", "strictfp", "super", "switch",
   "synchronized", "this", "throw", "throws", "transient", "try", "void", "volatile", "while", "true", "false", "null", "var", "yield", "record",
   "clone", "finalize", "getClass", "hashCode", "notify", "notifyAll", "toString", "wait", "_", "hv", "each", "each2", "each3", "each4", "each5", "each6"]
/-- Types that generated code uses. -/
def reservedTypes : List String := ["Rt", "BigInteger", "String", "Integer", "Long", "Boolean", "Object", "Record", "Enum", "Override"]
def upperName (s : String) : String := let s := cap (camel s); if s.front.isUpper then s else "X" ++ s
def typeName (s : String) : String := let s := upperName s; if reservedTypes.contains s || s == "List" then s ++ "_" else s
def safe (s : String) : String :=
  let s := uncap (camel s); let s := if s.front.isAlpha then s else "x" ++ s
  if keywords.contains s then s ++ "_" else s
def constant (s : String) : String := (snake s).toUpper

def quote (s : String) : String :=
  let unit (n : Nat) : String := let h := String.ofList (Nat.toDigits 16 n); "\\u" ++ "".pushn '0' (4 - h.length) ++ h
  "\"" ++ String.join (s.toList.map fun c =>
    let n := c.toNat
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n" else if c == '\r' then "\\r" else if c == '\t' then "\\t"
    else if 32 ≤ n && n < 127 then c.toString else if n < 0x10000 then unit n
    else unit (0xD800 + (n - 0x10000) / 0x400) ++ unit (0xDC00 + (n - 0x10000) % 0x400)) ++ "\""

def mask (w : Nat) : String := match w with | 8 => "0xffL" | 16 => "0xffffL" | _ => "0xffff_ffffL"
def long (n : Nat) : String := if n < 2 ^ 63 then s!"{n}L" else "0x" ++ String.ofList (Nat.toDigits 16 n) ++ "L"

/-- The name of a number, and its value. -/
def number (i : Int) : String :=
  if i == 0 then "BigInteger.ZERO" else if i == 1 then "BigInteger.ONE" else if i == 2 then "BigInteger.TWO" else if i == 10 then "BigInteger.TEN"
  else if i < 0 then s!"NEG_{i.natAbs}" else s!"N_{i}"
def numberDecl (i : Int) : String :=
  let v := if i.natAbs < 2 ^ 31 then s!"BigInteger.valueOf({i})" else if i.natAbs < 2 ^ 63 then s!"BigInteger.valueOf({i}L)" else s!"new BigInteger(\"{i}\")"
  s!"private static final BigInteger {number i} = {v};"

/-- `head(a, b)`, on one line if that is not long. -/
def call := Dyn.Layout.call "    " ""

/-- The record of constructor `k` of a type that has several. -/
def ctorName (base k : String) : String := let n := upperName k; if base == n || base.endsWith ("." ++ n) || reservedTypes.contains n then n ++ "Value" else n
def classOf (d : Data) (k : String) : String := s!"{d.base}.{ctorName d.base k}"

/-- The Java of a type; `box`: as an object. -/
partial def text (types : List (String × Data)) (box : Bool) (t : Ty) : String :=
  match t with
  | .nat | .int => "BigInteger" | .str => "String"
  | .char => if box then "Integer" else "int" | .u _ => if box then "Long" else "long"
  | .arr t => s!"Rt.Array<{text types true t}>"
  | t@(.fn ..) =>
    match t.uncurry with
    | ([a], r) => s!"java.util.function.Function<{text types true a}, {text types true r}>"
    | ([a, b], r) => s!"java.util.function.BiFunction<{text types true a}, {text types true b}, {text types true r}>"
    | _ => "Object"
  | .data l => if l == "Bool" then (if box then "Boolean" else "boolean") else
    match types.lookup l with
    | none => "Object"
    | some d => match d.shape, d.ctors with
      | .opt, [_, (_, [(_, t)])] => text types true t
      | _, _ => d.base ++ d.args

/-- `t` is an option of what Java holds without an object. -/
def optional (c : Go.Ctx) (t : Ty) : Bool :=
  let h := held c t
  h != t && (match h with | .char | .u _ => true | h => h == boolTy)

/-! ## The tree with what only the text says

The proofs are about trees without types (JavaTree.lean), and the text needs some: a cast says a class's arguments, and `new` whether it
has any. The same functions write the tree for both. For the text a class is `base|arguments|constructor` in it, a variable is declared
as what it is, and a part of an object is `.mem`. -/

def forText (d : Data) : Data := { d with base := d.base ++ "|" ++ d.args }
/-- The type as it is written, and what it is called in `new`. -/
def className (c : String) : String := match c.splitOn "|" with
  | [b, as] => b ++ as | [b, as, k] => s!"{b}.{ctorName b k}{as}" | _ => c
def newName (c : String) : String := match c.splitOn "|" with
  | [b, as] => b ++ (if as.isEmpty then "" else "<>") | [b, as, k] => s!"{b}.{ctorName b k}" ++ (if as.isEmpty then "" else "<>") | _ => c ++ "<>"
/-- A name for a value where it is of the class. -/
def valueName (c : String) : String := safe (((c.splitOn "|").getLast?).getD c)
/-- `types`: with their names; `objs`: whether a field is declared as one of its type's parameters, whose values are objects. -/
def wrText (types : List (String × Data)) (objs : String → String → Bool) : Dyn.Tree.Wr :=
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
      let x' := if o == .eq && boxed t x && boxed u y then .cast (text types false (held c' t)) x else chr t x
      (wr.cmp o no t u x y).map fun | .bin o _ _ => .bin o x' (chr u y) | x => x }
def howText (types : List (String × Data)) : Dyn.Tree.How := { Tree.how with given := fun _ x => x, typed := some (text types false) }

/-! ## Expressions -/

/-- 0 `?:`, 1 `||`, 2 `&&`, 3 `^`, 4 `&`, 5 `==`, 6 `<`, 7 `>>>`, 8 `+`, 9 `*`, 10 a sign, `!` or a cast, 12 anything closed. -/
abbrev Text := String × Nat
def level : String → Nat
  | "||" => 1 | "&&" => 2 | "^" => 3 | "&" => 4 | "==" | "!=" => 5 | "<" | "<=" | ">" | ">=" => 6 | ">>>" => 7 | "+" | "-" => 8 | _ => 9

/-- Names that no variable has: those of Java, and of the methods. -/
def notVars (fns : List String) : List String := keywords ++ fns
/-- Values that are known to be of a class, and their names as such. -/
abbrev Named := List (String × X × String)
/-- The variable that `x` is a part of, if it is one. -/
def root : X → Option String | .id x => some x | .mem e _ | .call (.mem e _) [] | .cast _ e => root e | _ => none
/-- What is still known where these have other values. -/
def Named.past (N : Named) (xs : List String) : Named := N.filter fun (_, x, _) => !xs.any (some · == root x)

/-- An expression of the tree as text, and how tightly it binds. -/
partial def expr (N : Named) (e : X) : P Text := do
  let on (p : Nat) (e : X) : P String := return paren p (← expr N e)
  let args (es : List X) : P (List String) := es.mapM fun e => return (← expr N e).1
  let num (i : Int) : P Text := do
    if ![0, 1, 2, 10].contains i then use s!"#{i}"
    return (number i, 12)
  match e with
  | .id x => return (x, 12)
  | .sym s => return (s, 12)
  | .str s => return (quote s, 12)
  | .int n "B" => num n
  | .un "-" (.int n "B") => num (-n)
  | .int n "L" => return (long n, 12)
  | .int n _ => return (toString n, 12)
  | .chr n => return (if n == 39 then "'\\''" else if n == 92 then "'\\\\'" else if 32 ≤ n && n < 127 then s!"'{Char.ofNat n}'" else toString n, 12)
  | .isNull e => return (s!"{← on 6 e} == null", 5)
  | .un "!" (.isNull e) => return (s!"{← on 6 e} != null", 5)
  | .un o e => return (s!"{o}{← on 10 e}", 10)
  | .bin "||" a b =>
    -- `&&` binds tighter, but not for every reader
    let side (e : X) : P Text := do let s ← expr N e; return if s.2 == 2 then (s!"({s.1})", 12) else s
    return (s!"{paren 1 (← side a)} || {paren 2 (← side b)}", 1)
  | .bin "&" a (.int n "L") => return (s!"{← on 12 a} & {mask (if n == 0xff then 8 else if n == 0xffff then 16 else 32)}", 4)
  | .bin "^" a b => return (s!"{← on 5 a} ^ {← on 5 b}", 3)
  | .bin o a b =>
    -- (comparisons do not chain)
    let p := level o
    return (s!"{← on (if p == 5 || p == 6 then p + 1 else p) a} {o} {← on (p + 1) b}", p)
  | .cond q a b => return (s!"{← on 1 q} ? {← on 1 a} : {← on 0 b}", 0)
  -- (nothing says so in the text)
  | .cast "there" e => expr N e
  | .cast c e => do
    if let some (_, _, y) := N.find? fun (c', x, _) => c' == c && Check.Read.sameX x e then use y; return (y, 12)
    return (s!"({className c}) {← on 10 e}", 10)
  | .isA e cs _ => return (s!"{← on 7 e} instanceof {", ".intercalate (cs.map className)}", 6)
  | .mem e "size()" => return (s!"BigInteger.valueOf({← on 12 e}.size())", 12)
  | .mem e f => return (s!"{← on 12 e}.{f}()", 12)
  | .idx e i => return (s!"{← on 12 e}.get({← match i with | .int n _ => pure (toString n) | i => do pure s!"{← on 12 i}.intValue()"})", 12)
  | .new c es => return (call s!"new {newName c}" (← args es), 12)
  | .obj "lambda" [(y, q)] => return (s!"{y} -> {(← expr N q).1}", 0)
  | .call (.id "BigInteger.valueOf") [e] => return (s!"BigInteger.valueOf({(← expr N e).1})", 12)
  | .call (.id f) es => return (call f (← args es), 12)
  | .call (.mem e f) [] => return (s!"{← on 12 e}.{f}()", 12)
  | .call (.mem e f) es =>
    let e ← on 12 e; let es ← args es
    return (if ["equals", "compareTo"].contains f then s!"{e}.{f}({", ".intercalate es})" else call s!"{e}.{f}" es, 12)
  | _ => throw "an expression that has no Java"

/-! ## Statements -/

/-- `}`, or `else` and the lines `b`; when `b` is one `if`, `else if`. -/
def elseLines (b : List String) : List String :=
  match b with
  | [] => ["}"]
  | h :: r =>
    if h.startsWith "if (" && r.getLast? == some "}" && r.dropLast.all (fun l => l.startsWith " " || l.startsWith "} else") then ("} else " ++ h) :: r
    else "} else {" :: inner b ++ ["}"]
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
/-- `switch`, with its cases: a short one in a line. -/
def cases (x : String) (arms : List (String × List String)) : List String :=
  s!"switch ({x}) \{" :: inner (arms.flatMap fun (h, b) =>
    match b with
    | [l] => if l.length + h.length ≤ 100 then [s!"{h} -> \{ {l} }"] else s!"{h} -> \{" :: inner b ++ ["}"]
    | b => s!"{h} -> \{" :: inner b ++ ["}"]) ++ ["}"]

/-- The lines of some statements. -/
partial def stmts (N : Named) : List S → P (List String)
  | [] => return []
  | .decl y t none :: rest => return s!"{t} {y};" :: (← stmts N rest)
  | .decl y t (some e) :: rest => return lines s!"{t} {y} = {(← expr N e).1};" ++ (← stmts N rest)
  | .set y e :: rest => return lines s!"{y} = {(← expr N e).1};" ++ (← stmts (N.past [y]) rest)
  | .ret e :: _ => return lines s!"return {(← expr N e).1};"
  | .cont :: _ => return ["continue;"]
  | .block b :: rest => return "{" :: inner (← stmts N b) ++ ["}"] ++ (← stmts (N.past (given b)) rest)
  | .loop b :: rest => return "while (true) {" :: inner (← stmts (N.past (given b)) b) ++ ["}"] ++ (← stmts (N.past (given b)) rest)
  | .ifS q a b :: rest => do
    let after (N : Named) (b : List S) : P (List String) := stmts (N.past (given b)) rest
    -- what the test says is so in what follows, if that is reached from it alone
    let on := b.isEmpty && leaves a
    let head (q : String) (a b : List String) : List String := s!"if ({q}) \{" :: inner a ++ elseLines b
    match classTest q with
    | none =>
      let q := (← expr N q).1
      let a' ← stmts N a; let b' ← stmts N b
      return head q a' b' ++ (← after N (if on then [] else a ++ b))
    | some (e, c, yes) =>
      let y ← fresh c
      let named := (c, e, y) :: N
      let test (used : Bool) : P String := return (← expr N (.isA e [c] none)).1 ++ (if used then " " ++ y else "")
      if yes then
        let (a', u) ← tracked y (stmts named a)
        let b' ← stmts N b
        return head (← test u) a' b' ++ (← after N (if on then [] else a ++ b))
      let a' ← stmts N a
      let (b', u) ← tracked y (stmts named (if on then rest else b))
      let q := s!"!({← test u})"
      if on then return head q a' [] ++ b'
      return head q a' b' ++ (← after N (a ++ b))
  | .switch e cs d :: rest => do
    let dl ← stmts N (d.getD [])
    let more ← stmts (N.past (given (d.getD []) ++ cs.flatMap (given ·.2.2))) rest
    -- another case may use the same names
    let before := (← get).temps
    let arms ← cs.mapM fun (ls, _, b) => match ls with
      | [.cls c] => do
        let y ← fresh c
        let ls ← stmts ((c, match e with | .cast _ e => e | e => e, y) :: N) b
        modify ({ · with temps := before })
        return (s!"case {className c} {y}", ls)
      | ls => return ("case " ++ ", ".intercalate (ls.map fun | .sym s => s | _ => "?"), ← stmts N b)
    return cases (← expr N e).1 (arms ++ (d.map fun _ => ("default", dl)).toList) ++ more
  | _ => throw "a statement that has no Java"

def localsOf := Dyn.Layout.localsOf Tree.how safe

/-! ## Classes -/

/-- The module's class, and the names that a record inside an interface hides. -/
structure Names where
  outer : String
  hidden : List String

/-- What a box holds. -/
def boxOf (t : String) : String := s!"Rt.Some<{t}>"

partial def javaType (m : Names) (box : Bool) (t : Expr) (mirrors : List Name := []) : MetaM String := do
  let calledAs ← TypeParams.calledAs
  let t ← whnfR (noId t)
  if t.isForall then
    return ← forallTelescope t fun xs b => do
      let ts ← xs.toList.mapM fun x => do javaType m true (← inferType x) mirrors
      let r ← javaType m true b mirrors
      match ts with
      | [a] => return s!"java.util.function.Function<{a}, {r}>"
      | [a, c] => return s!"java.util.function.BiFunction<{a}, {c}, {r}>"
      | _ => throwError "a callback takes one or two arguments"
  let args := t.getAppArgs
  let of (n : String) (as : Array Expr) : MetaM String := return s!"{n}<{", ".intercalate (← as.toList.mapM fun a => javaType m true a mirrors)}>" 
  match t.getAppFn.constName? with
  | some ``Nat | some ``Int => return "BigInteger"
  | some ``UInt64 | some ``UInt8 | some ``UInt16 | some ``UInt32 => return if box then "Long" else "long"
  | some ``Char => return if box then "Integer" else "int"
  | some ``String => return "String"
  | some ``Bool => return if box then "Boolean" else "boolean"
  | some ``List => of "Rt.List" #[args[0]!]
  | some ``Array => of "Rt.Array" #[args[0]!]
  | some ``Option => if ← nullable args[0]! then of "Rt.Some" #[args[0]!] else TypeParams.content .plain (javaType m true · mirrors) boxOf args[0]!
  | some ``Prod => of "Rt.Pair" #[args[0]!, args[1]!]
  | some ``Map => of "Rt.Map" #[args[0]!, args[1]!]
  | some ``Set => of "Rt.Set" #[args[0]!]
  | some c =>
    let nb := typeName (calledAs c).getString!
    let n := (if m.hidden.contains nb then s!"{m.outer}.{nb}" else nb) ++ (if mirrors.contains c then "Core" else "")
    let args ← TypeParams.args .plain (javaType m true · mirrors) boxOf t
    if args.isEmpty then return n else return s!"{n}<{", ".intercalate args}>"
  | none =>
    if let .fvar x := t then return ← TypeParams.name .plain x
    throwError "no Java type for{indentExpr t}"

def dataOf (m : Names) (t : TyInfo) (s : Shape) (mirrors : List Name := []) : MetaM Data := do
  let e ← whnfR (noId t.lean)
  let full ← javaType m true (if e.isAppOf ``Option then mkConst ``Nat else e) mirrors
  let (base, args) := match full.splitOn "<" with
    | [a] => (a, "")
    | a :: r => (a, "<" ++ "<".intercalate r)
    | [] => ("?", "")
  let kind : Kind := match e.getAppFn.constName? with
    | some ``List => .list | some ``Map => .map | some ``Set => .set | some ``Option => .opt | some ``Prod => .pair | _ => .user
  if kind == .opt then return { kind, shape := s, base := "Rt.Some", args := s!"<{← javaType m true e.appArg! mirrors}>", ctors := t.ctors }
  return { kind, shape := s, base, args, ctors := t.ctors }

/-- A condition that is true if `x` is not a `t`, how tightly it binds, and what a `t` is, in words; none if every
Java value is one. `deep`: what is in a list or an array is checked too, and those fields of an object that no constructor has checked
(Dyn/Inside.lean). `box`: `x` is an object. `k`: lambdas around. -/
partial def check (types : List (String × Data)) (deep box : Bool) (k : Nat) (x : String) (t : Ty) : Option (Text × String) := do
  let v := if k == 0 then "each" else s!"each{k + 1}"
  let fn (t : Ty) : Option (String × String) := (check (Dyn.Tree.inArray types) deep true (k + 1) v t).map fun (b, w) => (s!"{v} -> {b.1}", w)
  let missing : Text := (s!"{x} == null", 5)
  match t with
  | .fn .. => some (missing, "a function")
  | .nat => some ((s!"Rt.badNat({x})", 12), "a number, not negative")
  | .int => some (missing, "a number")
  | .str => some ((s!"Rt.badString({x})", 12), "a string without half surrogate pairs")
  | .char => some ((s!"Rt.badChar({x})", 12), "a character")
  | .u 64 => if box then some (missing, "a long") else none
  | .u w =>
    let t := s!"({x} & ~{mask w}) != 0"
    some (if box then (s!"{x} == null || {t}", 1) else (t, 5), s!"a number of {w} bits, not negative")
  | .arr t => match (if deep then fn t else none) with
    | some (f, w) => some ((s!"Rt.badArray({x}, {f})", 12), s!"an array of: {w}")
    | none => some (missing, "an array")
  | .data l =>
    if l == "Bool" then (if box then some (missing, "a boolean") else none) else
    let d ← types.lookup l
    match d.kind, d.shape, d.ctors with
    | .list, _, [_, (_, (_, t) :: _)] => if deep then let (f, w) ← fn t; some ((s!"Rt.badList({x}, {f})", 12), s!"a list of: {w}") else none
    | .map, _, [_, (_, fs)] =>
      if !deep then none else do
      let of (f : String) := (fs.lookup f).bind fun t => check (Dyn.Tree.inArray types) deep true (k + 1) s!"{v}.{safe f}()" t
      let (a, _) ← of "size"; let (b, wk) ← of "key"
      -- (there is a value that every Java value is one of: an option of a class)
      let (c, wv) := match of "val" with | some (c, w) => ([c], s!"; each value {w}") | none => ([], "")
      some ((s!"Rt.badMap({x}, {v} -> {" || ".intercalate ((a :: b :: c).map (paren 2))}, {quote d.mark})", 12), s!"a map, each key {wk}{wv}")
    | _, .opt, [_, (_, [(_, t)])] =>
      let (b, w) ← check types deep true k x t
      if b.1 == missing.1 then none else
      let b : Text := if b.1.startsWith (missing.1 ++ " || ") then ((b.1.drop (missing.1.length + 4)).toString, 1) else b
      some ((s!"{x} != null && {paren 3 b}", 2), s!"{w}, or null")
    | .opt, .nul, [_, (_, [(f, t)])] => let (b, w) ← check types deep true k s!"{x}.{safe f}()" t; some ((s!"{x} != null && {paren 3 b}", 2), s!"{d.base}, or null; {safe f}: {w}")
    | _, .nul, _ => none
    | _, .pair, [(_, [(_, a), (_, b)])] =>
      let parts := [(a, "first"), (b, "second")].filterMap fun (t, f) => check types deep true k s!"{x}.{f}()" t
      some ((" || ".intercalate (missing.1 :: parts.map fun p => paren 3 p.1), 1), s!"a pair of: {"; ".intercalate (parts.map (·.2))}")
    | _, _, _ =>
      let fields (x : String) (fs : List (String × Ty)) : List (String × (Text × String)) := if !deep || !(d.shape == Shape.struct || d.shape == Shape.union) then [] else
        (fs.filter (d.inside.contains ·.1)).filterMap fun (f, t) => (check types deep true k s!"{x}.{safe f}()" t).map (f, ·)
      let parts : List (String × List (String × (Text × String))) := d.ctors.map fun (c, fs) => (c, if d.shape == Shape.union then fields s!"(({classOf d c}{d.args}) {x})" fs else fields x fs)
      let qs := parts.flatMap fun (c, ps) => if d.shape != Shape.union then ps.map (paren 2 ·.2.1) else
        if ps.isEmpty then [] else
          let all := " || ".intercalate (ps.map (paren 2 ·.2.1))
          [s!"{x} instanceof {classOf d c}{d.args} && {if ps.length > 1 then s!"({all})" else paren 3 ((ps.map (·.2.1)).headD ("", 0))}"]
      if qs.isEmpty then some (missing, d.base) else
        some ((" || ".intercalate (missing.1 :: qs), 1), s!"{d.base}; {"; ".intercalate ((parts.flatMap (·.2)).map fun (f, _, w) => s!"{safe f}: {w}")}")

def refuse (place x : String) (c : Text × String) : List String :=
  lines (s!"if ({c.1.1}) " ++ call "throw Rt.refused" [quote place, quote c.2, x] ++ ";")

/-! ## Host-shaped boundaries (see Backend/Boundary.lean) -/

partial def javaHostType (m : Names) (box : Bool) (mirrors : List Name) (t : Expr) : MetaM String := do
  let calledAs ← TypeParams.calledAs
  let t ← whnfR (noId t)
  if t.isForall then
    return ← forallTelescope t fun xs b => do
      let ts ← xs.toList.mapM fun x => do javaHostType m true mirrors (← inferType x)
      let r ← javaHostType m true mirrors b
      match ts with
      | [a] => return s!"java.util.function.Function<{a}, {r}>"
      | [a, c] => return s!"java.util.function.BiFunction<{a}, {c}, {r}>"
      | _ => throwError "a callback takes one or two arguments"
  let args := t.getAppArgs
  let of (n : String) (as : Array Expr) : MetaM String := return s!"{n}<{", ".intercalate (← as.toList.mapM (javaHostType m true mirrors))}>"
  match t.getAppFn.constName? with
  | some ``Nat | some ``Int => return "BigInteger"
  | some ``UInt64 | some ``UInt8 | some ``UInt16 | some ``UInt32 => return if box then "Long" else "long"
  | some ``Char => return if box then "Integer" else "int"
  | some ``String => return "String"
  | some ``Bool => return if box then "Boolean" else "boolean"
  | some ``List => of "List" #[args[0]!]
  | some ``Array => of "List" #[args[0]!]
  | some ``Option => TypeParams.content .plain (javaHostType m true mirrors) (fun t => t) args[0]!
  | some ``Prod => of "Rt.Pair" #[args[0]!, args[1]!]
  | some ``Map | some ``Set => javaType m box t mirrors
  | some c =>
    let n := typeName (calledAs c).getString!
    let targs ← TypeParams.args .plain (javaHostType m true mirrors) boxOf t TypeParams.hostNull
    if targs.isEmpty then return n else return s!"{n}<{", ".intercalate targs}>"
  | none =>
    if let .fvar x := t then return ← TypeParams.name .plain x
    return ← javaType m box t mirrors

/-- The Java declaration of a user's type. -/
def declType (m : Names) (st : St) (data : List (String × Data)) (deep : Bool) (c : Name) (mirrors : List Name := []) : MetaM (List String) := do
  let calledAs ← TypeParams.calledAs
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  let some ti := st.types.find? (·.lean.isAppOf c) | return []
  let params ← TypeParams.params .plain c iv
  let n := typeName (calledAs c).getString! ++ (if mirrors.contains c then "Core" else "")
  let ps := if params.isEmpty then "" else s!"<{", ".intercalate params}>"
  -- a type with parameters is written once: a field is checked if every use of the type asks the same, here and in the files that import it
  let all := st.types.toList.filter (·.lean.isAppOf c)
  let open_ ← Dyn.Tree.ofParams c
  -- the types that a cast from `Object` to is checked by Java, so that a check can ask it
  let castable (t : Ty) : Bool := match t with
    | .nat | .int | .str | .char | .u _ => true
    | .data l => l == "Bool" || (data.lookup l).any fun d => d.kind == .user && d.shape == .struct && d.args.isEmpty
    | _ => false
  let cast (t : Ty) (x : String) : String := s!"(({text data true t}) (Object) {x})"
  let usesSay ← Dyn.Tree.usesSay c
  -- (of a type that isn't made of itself, a function asks about the elements, whose type is for each use to say)
  let again ← Dyn.Tree.usesSay.again c
  let checked (k i : Nat) (f ty : String) : Option (Text × String) :=
    if usesSay k i then none else
    let deep := deep && !open_ k i
    -- the check of the field as a use of the type has it
    let plain (t : Ty) : Option (Text × String) :=
      -- a field of one of the type's parameters, or a pair with one in it, is what the uses say it is
      let q := check data deep false 0 f t
      let mentions := (ty.splitToList fun c => !(c.isAlphanum || c == '_')).any params.contains
      let isPair (l : String) := (data.lookup l).any (·.shape == .pair)
      let pairs : Bool := match t with
        | .data l => isPair l || (match data.lookup l with | some { shape := .opt, ctors := [_, (_, [(_, .data u)])], .. } => isPair u | _ => false)
        | _ => false
      if (params.contains ty || (mentions && pairs)) && q.any (·.1.1 != s!"{f} == null") then
        -- (a sum has no cast that the proofs know: `JavaHost.classed`)
        let sum : Bool := match t with | .data l => (data.lookup l).any fun d => d.kind == .user && d.shape == .union | _ => false
        if sum then none else check data deep false 0 (cast t f) t
      else q
    -- the same, asking also what only a cast or a walk of an array's elements can tell
    let closer (t : Ty) : Option (Text × String) :=
      if !open_ k i then
        if params.contains ty && castable t then (check data deep true 0 (cast t f) t).orElse fun _ => plain t else plain t
      else match t with
        -- where the field's type is made of the type's parameters, only the elements of an array are asked about, each as what
        -- it is said to be
        | .arr u =>
          if !castable u || !again then plain t else
          match check data true true 1 (cast u "each") u with
          | some (b, w) => some ((s!"Rt.badArray({f}, each -> {b.1})", 12), s!"an array of: {w}")
          | none => plain t
        | _ => plain t
    -- one check for all the uses, or none
    let agreed (of : Ty → Option (Text × String)) : Option (Text × String) :=
      let cs := all.map fun t => do
        let (_, fs) ← t.ctors[k]?; let (_, t) ← fs[i]?
        of t
      match cs with | a :: r => if r.all (· == a) then a else none | [] => none
    (agreed closer).orElse fun _ => agreed plain
  let body (k : Nat) (n shown impl vis : String) (cn : Name) : MetaM (List String) := do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let ts ← (← Leanto.Frontend.dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do javaType m false (← inferType y) mirrors
      let fs := (((ti.ctors[k]?.map (·.2)).getD []).map (·.1)).map safe
      distinct n fs
      let cs := (fs.zip ts).zipIdx.flatMap fun ((f, ty), i) => match checked k i f ty with | some c => refuse s!"{shown}.{f}" f c | none => []
      let head := call s!"{vis}record {n}{ps}" ((ts.zip fs).map fun (t, f) => s!"{t} {f}") ++ impl
      if cs.isEmpty then return lines (head ++ " {}")
      -- a cast to a type that has arguments is one that javac cannot check
      let unchecked := (List.range fs.length).any fun i => (checked k i (fs.getD i "") (ts.getD i "")).any fun c => (c.1.1.splitOn ">) (Object) ").length > 1
      let quiet := if unchecked then ["@SuppressWarnings(\"unchecked\")"] else []
      return lines (head ++ " {") ++ inner (quiet ++ s!"public {n} \{" :: inner cs ++ ["}"]) ++ ["}"]
  match shapeOf ti with
  | .enum => return [s!"public enum {n} \{ {", ".intercalate (ti.ctors.map (constant ·.1))} }"]
  | .struct => body 0 n n "" "public " iv.ctors.head!
  | _ =>
    let cs := ti.ctors.map fun (k, _) => ctorName n k
    distinct n cs
    let ds ← (iv.ctors.zip cs).zipIdx.mapM fun ((cn, k), i) => body i k s!"{n}.{k}" s!" implements {n}{ps}" "" cn
    return s!"public sealed interface {n}{ps} \{" :: inner ([""].intercalate ds) ++ ["}"]

/-- The class's text, and each exported function's public name. `Gen`'s schema uses the same list. `look` sees each method's
text, without the checks of what other code passes in. -/
def moduleText (st : St) (roots : List Name) (outer : String) (package : String := "gen") (look : Check.Look := fun _ _ _ _ => pure ()) : MetaM (String × List (String × String × List String)) := do
  let calledAs ← TypeParams.calledAs
  -- Except is not mirrored: its generic records hold host values as well as core ones
  let plan ← plan st roots "Java" (cfgOf st) (generic := (· != ``Except))
  let mirrorNamesB := plan.mirrorNames; let wrappedB := plan.wrapped; let cfg := plan.cfg; let js := plan.js
  let types ← usedTypes st
  -- (a type with a host twin prints as `<Name>Core`, its twin as `<Name>`)
  let named := (types.toList.filter (!st.twinTypes.contains ·)).map fun c => (c, typeName (calledAs c).getString!)
  let typeNames := named.map (·.2)
  if let some (c, _) := named.find? (·.2 == outer) then
    throwError "{c} would be called {outer} in the generated code, as the class that it is in: rename it, or the module"
  distinctTypes (named.map fun (c, n) => (c, [n]))
  let mut hidden := []
  for c in types do
    if let some ti := st.types.find? (·.lean.isAppOf c) then
      if shapeOf ti == .union then hidden := hidden ++ ti.ctors.map fun (k, _) => ctorName (typeName (calledAs c).getString!) k
  if hidden.any reservedTypes.contains then throwError "a constructor is called as one of {reservedTypes}"
  let m : Names := ⟨outer, hidden⟩
  let data ← st.types.toList.zip cfg.D |>.mapM fun (t, (l, d)) => return (l, ← dataOf m t d.shape mirrorNamesB)
  let (made, data, deep) ← Dyn.Tree.lookInside st data
  -- Java reads `\u` in a comment too
  let comment (ls : List String) : List String := starDoc (ls.map (·.replace "\\" "&#92;"))
  let ds ← types.toList.mapM fun c => do
    let d ← declType m st made (deep c) c mirrorNamesB
    if d.isEmpty then return d
    return comment (← docOf c) ++ d
  let isRoot := isRoot st roots
  let mut fns : List (String × String) := []
  for f in st.fns.toList.filter isRoot ++ st.fns.toList.filter (!isRoot ·) do
    fns := fns ++ [(f.name, freeName (keywords ++ fns.map (·.2)) (safe f.name))]
  let calls := js.flatMap fun (_, fn) => fn.body.flatMap called
  let pubB := (st.fns.toList.filter fun f => wrappedB.contains f.name).foldl (fun acc f =>
    let want := (fns.lookup f.name).getD (safe f.name)
    acc ++ [(f.name, freeName (keywords ++ (fns.filter (·.1 != f.name)).map (·.2) ++ acc.map (·.2)) want)]) []
  let pubPlain := (st.fns.toList.filter fun f => isRoot f && !wrappedB.contains f.name).map fun f => (f.name, (fns.lookup f.name).get!)
  let pub := (st.fns.toList.filter isRoot).map fun f => (f.name, ((pubB.lookup f.name) <|> (fns.lookup f.name)).get!)
  let shared := pubPlain.filter fun (f, _) => calls.contains f
  fns := fns.map fun (f, n) => if (shared.lookup f).isSome || wrappedB.contains f then (f, freeName (keywords ++ fns.map (·.2)) (n ++ "Unchecked")) else (f, n)
  let mut out : List (List String) := []
  let mut numbers : List String := []
  let types' := ("Bool", ({ kind := .bool, shape := .bool, base := "boolean", args := "", ctors := boolDef.ctors } : Data)) :: data
  let world : Check.World := { types := types', sigs := cfg.S, fns, field := safe }
  let typesT := (Dyn.Tree.optional types').map fun (l, d) => (l, forText d)
  let ofParam ← st.types.toList.mapM fun t => do
    let whole ← match t.lean.getAppFn.constName? with | some c => Dyn.Tree.ofParams c true | none => pure fun _ _ => false
    return (t.label, t.ctors.zipIdx.flatMap fun ((_, fs), k) => fs.zipIdx.filterMap fun ((f, _), i) => if whole k i then some f else none)
  let objs (l f : String) : Bool := (ofParam.lookup l).any (·.contains f)
  let cx : Dyn.Tree.Cx := { types := .of typesT, sigs := .of cfg.S, fns := .of fns, field := safe, variant := ("|" ++ ·), word := constant, free := fun _ x => x }
  let used := notVars ((fns ++ pub).map (·.2))
  for (f, (_, fn)) in (st.fns.toList.zip js).filter (fun (f, _) => !st.omitFns.contains f.name) do
    let some (ts, r) := cfg.S.lookup f.name | throwError f.name
    -- the public signature: with a host twin, the twin's (a top-level array a `java.util.List`,
    -- an array inside another type the runtime's `Rt.Array`, which is one)
    let twinF := (st.twins.lookup f.name).bind fun tw => st.fns.toList.find? (·.name == tw)
    let sigH ← match twinF with
      | some tf => lambdaTelescope tf.lean fun xs b => do
        let top (t : Expr) : MetaM String := do
          let t ← whnfR t
          if t.isAppOfArity ``Array 1 then return s!"List<{← javaType m true t.appArg! mirrorNamesB}>"
          javaType m false t mirrorNamesB
        return (← xs.toList.mapM fun x => do top (← inferType x), ← top (← inferType b))
      | none => lambdaTelescope f.lean fun xs b => do
        let ps ← xs.toList.mapM fun x => do javaHostType m false mirrorNamesB (← inferType x)
        return (ps, ← javaHostType m false mirrorNamesB (← inferType b))
    let some n := fns.lookup f.name | throwError f.name
    -- (the tree that the proofs are about, and what the text says of types)
    let vars := localsOf typesT cx used fn ts
    let some tree := Dyn.Tree.fn (wrText types' objs) (howText types') 1000 { cx with free := Dyn.Tree.naming .empty vars } n fn ts r | throwError "{f.name}: leanto has no Java for a part of it"
    let go : P (List (List String) × List String) := do
      let body ← stmts [] tree.body
      let ps := tree.params.map (·.1)
      let method (vis n : String) (body : List String) : List String :=
        lines (call s!"{vis} static {text data false r} {n}" ((ps.zip ts).map fun (p, t) => s!"{text data false t} {p}") ++ " {") ++ inner body ++ ["}"]
      let checks := (ps.zip ts).flatMap fun (p, t) => match check types' true false 0 p t with
        | some q => refuse s!"{(pub.lookup f.name).getD ""}: {p}" p q | none => []
      match shared.lookup f.name with
      | some shownAs => return ([method "public" shownAs (checks ++ lines s!"return {call n ps};"), method "public" n body], method "public" n body)
      | none =>
        if wrappedB.contains f.name then
          let place (p : String) : String := s!"{(pub.lookup f.name).getD ""}: {p}"
          let pubN := (pubB.lookup f.name).getD n
          let psH := (ps.zip sigH.1).map fun (p, t) => s!"{t} {p}"
          -- the wrapper calls the host twin (proved, over arrays): a list argument is copied into an array (`Rt.Array.copyOf`, none for
          -- one already) and checked as the twin's, and the twin's array result is a `java.util.List` as it is
          let some (twN, twTs) := (st.twins.lookup f.name).bind fun tw => return (← fns.lookup tw, (← st.fns.toList.find? (·.name == tw)).sig.1) | throw f.name
          -- each argument, its twin's type, and whether it is copied into an array (only an array is)
          let arr : List (String × Ty × Bool) := (ps.zip twTs).map fun (x : String × Ty) =>
            (x.1, x.2, match x.2 with | .arr _ => true | _ => false)
          let nm (a : String × Ty × Bool) : String := bif a.2.2 then a.1 ++ "_" else a.1
          let convT : List String := arr.flatMap fun (a : String × Ty × Bool) =>
            bif a.2.2 then
              lines (s!"if ({a.1} == null) " ++ call "throw Rt.refused" [quote (place a.1), quote "a value, not null", a.1] ++ ";") ++
              lines s!"{text data false a.2.1} {nm a} = Rt.Array.copyOf({a.1});"
            else []
          let checksT : List String := arr.flatMap fun (a : String × Ty × Bool) => match check types' true false 0 (nm a) a.2.1 with
            | some q => refuse (place a.1) (nm a) q
            | none => []
          let wrapper := lines (call s!"public static {sigH.2} {pubN}" psH ++ " {") ++ inner (convT ++ checksT ++ [s!"return {twN}({", ".intercalate (arr.map nm)});"]) ++ ["}"]
          return ([wrapper, method "public" n body], method "public" n body)
        else return ([if isRoot f then method "public" n (checks ++ body) else method "private" n body], method "private" n body)
    match go.run { temps := (vars.map (·.2.1)).reverse ++ used } with
    | .ok ((t, core), s) => do
      look world f.name fn ("\n".intercalate core)
      let doc := comment (← fnDoc st roots f)
      out := out ++ match t with | t :: r => (doc ++ t) :: r | [] => []
      numbers := numbers ++ (s.used.filter (·.startsWith "#")).map (·.drop 1 |>.toString)
    | .error e => throwError "{f.name}: {e}"
  let ns := (numbers.eraseDups.filterMap String.toInt?).mergeSort (· ≤ ·)
  let blocks := (if ns.isEmpty then [] else [ns.map numberDecl]) ++ [[s!"private {outer}() \{}"]] ++ ds.filter (!·.isEmpty) ++ out
  let body := [""].intercalate blocks
  let imports := if body.any fun l => (l.splitOn "BigInteger").length > 1 then ["import java.math.BigInteger;"] else []
  let imports := imports ++ (if body.any fun l => (l.splitOn "Rt.").length > 1 then ["import leanto.Rt;"] else [])
  let imports := imports ++ (if body.any fun l => (l.splitOn "java.util.List").length > 1 || (l.splitOn "List<").length > 1 then ["import java.util.List;"] else [])
  return ("\n".intercalate (["// Generated by leanto. Do not edit.", s!"package {package};", ""] ++ imports ++ ["", s!"public final class {outer} \{"] ++ inner body ++ ["}", ""]), pub.map fun (n, p) => (n, p, List.replicate (((st.fns.toList.find? (·.name == n)).map (·.sig.1.length)).getD 0) "value"))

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
  IO.FS.writeFile path text
  logInfo m!"proved from Lean to Java, {st.fns.size} functions: {thms}"

end Leanto.Backend.Java
