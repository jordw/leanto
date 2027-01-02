import Leanto.Backend.Go.GoChecks
import Leanto.Backend.Module
import Leanto.Backend.TypeParams
import Leanto.Backend.TypeScript.TSSyntax
import Leanto.Frontend.TwinRun
import Leanto.Backend.Go.GoOps
import Leanto.Backend.Check.World
import Leanto.Backend.Check.Code
import Leanto.Backend.Go.GoSyntax
import Leanto.Backend.Links
/-!
# The same trees as a Go file

The trees of Leanto/Verification/JS.lean as Go's (GoAst.lean), with Go's operations (GoOps.lean). gen proves of every file that it does what the
tree means (GoText.lean):

* `null` and an object of fields (`Shape.nul`: a list, a map, an option) are `nil` and a pointer;
* a list of characters is an `rt.Chars`, whose fields are read with `Head()` and `Tail()`;
* an object with a `tag` (`Shape.union`) is an interface value that holds a struct per constructor,
  and what reads a field of it first asserts which one it is, which an enclosing test has settled;
* a constructor's name (`Shape.enum`) is a named constant.

Go needs to know types where JavaScript does not, so the printer works them out as it goes.
-/
namespace Leanto.Backend.Go
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS
open Check.Code (X)

/-! ## Names -/

/-- Words of Go's, and names that generated code uses. -/
def reserved : List String :=
  ["break", "case", "chan", "const", "continue", "default", "defer", "else", "fallthrough", "for", "func", "go", "goto",
   "if", "import", "interface", "map", "package", "range", "return", "select", "struct", "switch", "type", "var",
   "any", "bool", "byte", "error", "rune", "string", "uint8", "uint16", "uint32", "uint64", "int", "nil", "true", "false",
   "append", "cap", "copy", "len", "make", "new", "panic", "min", "max", "clear", "close", "delete", "print", "println",
   "complex", "real", "imag", "recover", "iota", "init", "main", "rt", "ok", "_"]
partial def freeName (taken : List String) (x : String) (k : Nat := 1) : String :=
  let n := if k == 1 then x else s!"{x}{k}"
  if taken.contains n then freeName taken x (k + 1) else n

def runeLit (n : Nat) : Ast.E := if 32 ≤ n && n < 127 then .chr n else .conv (.name "rune") (.int n)

/-! ## What the printer knows -/

/-- The value that `path` reads was made by `ctor`; `name`: a variable that holds it as that struct. -/
structure Fact where
  path : String
  ctor : String
  name : Option String
structure Ctx where
  types : List (String × Data)
  sigs : Sigs
  fns : List (String × String)
  /-- this function's variables: their types and their Go names -/
  tys : List (String × Ty) := []
  locals : List (String × String) := []
  /-- every name in use -/
  taken : List String := []
  facts : List Fact := []
  /-- a constructor that the value at a path was not made by -/
  nots : List (String × String) := []
  /-- what is read is read for certain: not after `&&` or `||` -/
  certain : Bool := true
  /-- what the types with constructors are in Go -/
  full : List (String × Ast.Ty) := []

structure Out where
  /-- the variables that the code uses -/
  used : List String := []
  /-- what goes before the statement being written -/
  before : List Ast.S := []
  /-- names given to copies -/
  temps : List String := []
  /-- the variables of the tree that have names -/
  named : List (String × String) := []

abbrev P := StateT Out (Except String)
def use (x : String) : P Unit := modify fun s => { s with used := x :: s.used }
/-- What `p` writes, and whether it uses `x`, a name declared for it. -/
def tracked {α} (x : String) (p : P α) : P (α × Bool) := do
  let before := (← get).used
  modify ({ · with used := [] })
  let a ← p
  let used := (← get).used
  modify ({ · with used := before ++ used.filter (· != x) })
  return (a, used.contains x)

partial def pathKey : JE → Option String
  | .var x => some x
  | .mem e f => (pathKey e).map (s!"{·}.{f}")
  | .idx e i => (pathKey e).map (s!"{·}.{i}")
  | _ => none

/-- (`?` is what `typeOf` makes of `none` and `[]` by themselves.) -/
def noType (l : String) : String :=
  if l == "?" then "leanto can't tell the type of a part of it: a `none` or an empty list that is taken apart where it is made" else s!"no type for {l}"
def arrOf : Ty → P Ty | .arr t => pure t | _ => throw "not an array"
def labelOf : Ty → P String | .data l => pure l | _ => throw "no constructors"
def Ctx.data (c : Ctx) (l : String) : P Data :=
  match c.types.lookup l with | some d => pure d | none => throw (noType l)
partial def Ctx.go (c : Ctx) : Ty → P Ast.Ty
  | t@(.fn ..) => do
    let (as, r) := t.uncurry
    return .func (← as.mapM c.go) [← c.go r]
  | .nat => pure (.app ["rt", "Nat"] []) | .int => pure (.app ["rt", "Int"] []) | .str => pure (.name "string") | .char => pure (.name "rune")
  | .u w => pure (.name s!"uint{w}")
  | .arr t => return .slice (← c.go t)
  | .data l => match c.full.lookup l with | some t => pure t | none => throw (noType l)
/-- The type of what constructor `k` of `d`, the type `l`, makes. -/
def Ctx.made (c : Ctx) (l : String) (d : Data) (k : String) : Ast.Ty :=
  .app (path (d.base ++ k)) (match c.full.lookup l with | some (.app _ as) | some (.ptr (.app _ as)) => as | _ => [])
def Ctx.name (c : Ctx) (x : String) : P String :=
  match c.locals.lookup x with | some y => pure y | none => throw s!"no variable {x}"

/-- The constructor that the value at `e` is known to have. -/
def Ctx.known (c : Ctx) (d : Data) (e : JE) : Option Fact := do
  let k ← pathKey e
  match c.facts.find? (·.path == k) with
  | some f => some f
  | none =>
    match d.ctors.filter fun (n, _) => !c.nots.contains (k, n) with
    | [(n, _)] => some ⟨k, n, none⟩
    | _ => none

def listL (c : Ctx) (t : Ty) : P Ty := let l := "List<" ++ t.key ++ ">"; return match c.types.lookup l with | _ => .data l
def Ctx.elem (c : Ctx) (l : String) : P Ty := do
  match (← c.data l).ctors with
  | [_, (_, (_, t) :: _)] => return t
  | _ => throw s!"not a list: {l}"

mutual
partial def tyOf (c : Ctx) : JE → P Ty
  | .var x => match c.tys.lookup x with | some t => pure t | none => throw s!"no type for {x}"
  | .big _ n => pure (if n then .nat else .int)
  | .num _ _ => pure .char
  | .mem e f => return (← field c e f).2.2
  | .idx e i => do
    let .data l ← tyOf c e | throw "not a pair"
    match (← c.data l).ctors with
    | [(_, fs)] => match fs[i]? with | some (_, t) => pure t | none => throw "pair"
    | _ => throw "not a pair"
  | .call f _ => match c.sigs.lookup f with | some (_, r) => pure r | none => throw s!"no function {f}"
  | .host f _ _ => return (← tyOf c f).uncurry.2
  | .prim o es => do
    match o, es with
    | .natAdd, _ | .natSub, _ | .natMul, _ | .natDiv, _ | .natMod, _ | .intToNat, _ | .uToNat _, _ | .charToNat, _ | .arrSize, _ => pure .nat
    | .intAdd, _ | .intSub, _ | .intMul, _ | .intDiv, _ | .intMod, _ | .intOfNat, _ => pure .int
    | .uOfNat w, _ | .uAdd w, _ | .uSub w, _ | .uMul w, _ | .uXor w, _ | .uShr w, _ => pure (.u w)
    | .strAppend, _ | .strOfChars, _ | .natRepr, _ => pure .str
    | .strChars, _ => listL c .char
    | .charOfNat, _ => pure .char
    | .arrEmpty t, _ => pure (.arr t)
    | .arrGet, a :: _ => do arrOf (← tyOf c a)
    | .arrSet, a :: _ | .arrPush, a :: _ | .arrAppend, a :: _ | .arrSlice, a :: _ | .listRevAppend, a :: _ => tyOf c a
    | .arrOfList, a :: _ => return .arr (← c.elem (← labelOf (← tyOf c a)))
    | .arrToList, a :: _ => do listL c (← arrOf (← tyOf c a))
    | _, _ => pure boolTy
  | .bool _ | .not _ | .and .. | .or .. | .isNull _ | .eqs .. | .ncmp .. => pure boolTy
  | _ => throw (noType "?")
/-- The type of `e`, the constructor that has field `f`, and the field's type. -/
partial def field (c : Ctx) (e : JE) (f : String) : P (Data × String × Ty) := do
  let .data l ← tyOf c e | throw s!"field {f} of no structure"
  let d ← c.data l
  let ctor ← match d.shape with
    | .union => match c.known d e with | some k => pure k.ctor | none => throw s!"{f} of {l}, whose constructor is not known"
    | .nul => match d.ctors with | [_, (n, _)] => pure n | _ => throw l
    | _ => match d.ctors with | [(n, _)] => pure n | _ => throw l
  match (d.ctors.lookup ctor).bind (·.lookup f) with
  | some t => return (d, ctor, t)
  | none => throw s!"{l}.{ctor} has no field {f}"
end

def try? (c : Ctx) (e : JE) : P (Option Ty) := do try return some (← tyOf c e) catch _ => return none

def isChars (c : Ctx) : Ty → P Bool | .data l => return (← c.data l).kind == .chars | _ => return false

/-- What `c` being `b` says: constructors that values have, and have not. -/
partial def says (b : Bool) : JE → List (JE × String) × List (JE × String)
  | .not e => says (!b) e
  | .eqs (.mem e "tag") s => if b then ([(e, s)], []) else ([], [(e, s)])
  | .and x y => if b then let p := says b x; let q := says b y; (p.1 ++ q.1, p.2 ++ q.2) else ([], [])
  | .or x y => if b then ([], []) else let p := says b x; let q := says b y; (p.1 ++ q.1, p.2 ++ q.2)
  | _ => ([], [])
def Ctx.learn (c : Ctx) (b : Bool) (e : JE) : Ctx :=
  let (yes, no) := says b e
  { c with facts := yes.filterMap (fun (e, s) => (pathKey e).map fun k => ⟨k, s, none⟩) ++ c.facts
           nots := no.filterMap (fun (e, s) => (pathKey e).map (·, s)) ++ c.nots }
/-- `x` has a new value. -/
def Ctx.forget (c : Ctx) (x : String) : Ctx :=
  let of (k : String) : Bool := k == x || k.startsWith (x ++ ".")
  { c with facts := c.facts.filter (!of ·.path), nots := c.nots.filter (!of ·.1) }

/-! ## Expressions -/

/-- `x`, or `x2`, …: a name not in use. -/
def Ctx.free (c : Ctx) (x : String) : P String := do
  let x := match (x.toList.reverse.dropWhile Char.isDigit).reverse with | [] => "x" | cs => String.ofList cs
  return freeName (reserved ++ c.taken ++ (← get).temps) x
/-- A name for the value at `e`. -/
def Ctx.nameFor (c : Ctx) (e : JE) : P String :=
  c.free <| match e with
    | .var x => (c.locals.lookup x).getD x
    | .mem _ f => uncap (camel f)
    | .idx .. => "part"
    | _ => "x"
/-- The value most of whose fields a struct's are, if there is one. -/
def copyOf (fs : List String) (es : List JE) : Option JE :=
  es.findSome? fun
    | .mem e _ =>
      let n := (fs.zip es).countP fun (f, e') => match e' with
        | .mem e'' g => f == g && (pathKey e).isSome && pathKey e == pathKey e''
        | _ => false
      if 2 ≤ n ∧ es.length ≤ 2 * n then some e else none
    | _ => none

/-- `x`, in parentheses if its precedence is below `want` (the other printers use it). -/
def paren (want : Nat) (x : String × Nat) : String := if x.2 < want then s!"({x.1})" else x.1

/-- `f(es)`, of a function of this file, of another or of rt.go; `ts`: its type arguments. -/
def fnCall (f : String) (es : List Ast.E) (ts : List Ast.Ty := []) : Ast.E := .call (.name (path f) ts) es false
/-- `e.f(es)` -/
def methodOf (e : Ast.E) (f : String) (es : List Ast.E := []) : Ast.E := .call (.mem e f) es false
def uint (w : Nat) (e : Ast.E) : Ast.E := .conv (.name s!"uint{w}") e
def intLit (i : Int) : Ast.E := if i < 0 then .un "-" (.int i.natAbs) else .int i.natAbs
def nil : Ast.E := .id "nil"

/-- Go cannot tell the type of what this is: it is `nil`, or the struct of one constructor. -/
def Ctx.vague (c : Ctx) (t : Ty) (e : JE) : P Bool := do
  match e, t with
  | .null, .data l => return (← c.data l).kind != .chars
  | .null, _ => return true
  | .obj .., .data l => return (← c.data l).shape == .union
  | .prim .. , _ | _, _ => return false
def isConst : JE → Bool
  | .num .. | .prim (.uOfNat _) [.big ..] => true
  | .prim (.uAdd _) [a, b] | .prim (.uSub _) [a, b] | .prim (.uMul _) [a, b] | .prim (.uXor _) [a, b] | .prim (.uShr _) [a, b] =>
    isConst a && isConst b
  | _ => false

/-- The list `x :: xs` made of the head and the tail of one list `e` (a name or a field path),
which is `e`: Lean's pattern match took `e` apart, and the Go does not put it together again. -/
partial def rebuilt : List JE → Option JE
  | [.mem p "head", y] =>
    let ys := match y with | .obj _ ys => rebuilt ys | _ => none
    match ys.getD y with
    | .mem q "tail" => if (pathKey p).isSome && pathKey p == pathKey q then some p else none
    | _ => none
  | _ => none

mutual
/-- `e`, a value of type `t`. -/
partial def expr (c : Ctx) (t : Ty) (e : JE) : P Ast.E := do
  let bool (e : JE) : P Ast.E := expr c boolTy e
  match e with
  | .var x => use x; return .id (← c.name x)
  | .big i true => return if i.toNat < 2 ^ 64 then fnCall "rt.NatOf" [intLit i] else fnCall "rt.NatFromString" [.str (toString i)]
  | .big i false => return if -(2 ^ 63) ≤ i ∧ i < 2 ^ 63 then fnCall "rt.IntOf" [intLit i] else fnCall "rt.IntFromString" [.str (toString i)]
  | .num n _ => return runeLit n
  | .str s => match t with
    | .data l => return .name (path ((← c.data l).base ++ exported s)) []
    | _ => return .str s
  | .bool b => return .id (toString b)
  | .null => return if ← isChars c t then .lit (.app ["rt", "Chars"] []) [] else nil
  | .obj fs es => do
    let .data l := t | throw "an object of no type"
    let d ← c.data l
    let build (made ctor : String) (fs : List String) (es : List JE) : P Ast.E := do
      let some ts := d.ctors.lookup ctor | throw s!"{l} has no constructor {ctor}"
      return .lit (c.made l d made) (← (fs.zip es).mapM fun (f, e) => do
        let some t := ts.lookup f | throw s!"{l} has no field {f}"
        return (exported f, ← expr c t e))
    if d.kind == .opt then
      -- an option made of what another holds is that one
      if let [.mem o _] := es then if (← try? c o) == some t then return ← expr c t o
    if let (.struct, [(_, ts)], some e, true) := (d.shape, d.ctors, copyOf fs es, c.certain) then
      if (← try? c e) == some t then
        let new := (fs.zip es).filter fun (f, e') => match e' with
          | .mem e'' g => !(f == g && pathKey e == pathKey e'')
          | _ => true
        if new.isEmpty then return ← expr c t e
        let x ← expr c t e
        let xs ← new.mapM fun (f, e) => do
          let some t := ts.lookup f | throw s!"{l} has no field {f}"
          return (exported f, ← expr c t e)
        -- (the copy's name is one that none of these used)
        let y ← c.nameFor e
        let ls : List Ast.S := .decl [y] [x] :: xs.map fun (f, x) => .set [.mem (.id y) f] [x]
        modify fun s => { s with before := s.before ++ ls, temps := y :: s.temps }
        return .id y
    match d.shape, d.ctors, es with
    | .union, _, .str k :: es => build (exported k) k (fs.drop 1) es
    | .struct, [(k, _)], _ => build "" k fs es
    | .nul, [_, (_, [(_, t)])], [e] => if d.kind == .opt then func c "rt.Some" [(t, e)] [t] else throw l
    | .nul, [_, (k, ts)], _ =>
      if d.kind == .chars || d.kind == .list then
        if let some e := rebuilt es then return ← expr c t e
      if d.kind == .chars then
        let [x, y] := es | throw l
        -- a list written out
        let rec all : JE → Option (List JE)
          | .obj _ [x, l] => (all l).map (x :: ·)
          | .null => some []
          | _ => none
        match all y with
        | some ys => return ← func c "rt.CharsOf" ((x :: ys).map (.char, ·)) []
        | none => return ← func c "rt.ConsChar" [(.char, x), (t, y)] []
      if d.kind == .list then
        match ts, es with
        | [(_, a), (_, b)], [x, y] => func c "rt.Cons" [(a, x), (b, y)] [a]
        | _, _ => throw l
      else return .un "&" (← build "" k fs es)
    | _, _, _ => throw s!"an object of type {l}"
  | .arr es => do
    let .data l := t | throw "a pair of no type"
    match (← c.data l).ctors, es with
    | [(_, [(_, a), (_, b)])], [x, y] => func c "rt.PairOf" [(a, x), (b, y)] [a, b]
    | _, _ => throw s!"a pair of type {l}"
  | .spread .. | .cond .. => throw "a form that Go has not"
  | .mem e f => do
    let (d, ctor, _) ← field c e f
    if d.kind == .opt then return .un "*" (← expr c t e)
    if d.kind == .chars then return methodOf (← operand c e) (exported f)
    if d.shape == .union then
      if let some ⟨_, _, some y⟩ := c.known d e then use y; return .mem (.id y) (exported f)
      return .mem (.is (← operand c e) (c.made (← labelOf (← tyOf c e)) d (exported ctor))) (exported f)
    return .mem (← operand c e) (exported f)
  | .idx e i => return .mem (← operand c e) (if i == 0 then "A" else "B")
  | .isNull e => isNull c e false
  | .eqs (.mem e "tag") s => do
    let .data l ← tyOf c e | throw "tag"
    let d ← c.data l
    if let some k := c.known d e then return .id (toString (k.ctor == s))
    return fnCall "rt.Is" [← expr c (.data l) e] [c.made l d (exported s)]
  | .eqs e s => do let et ← tyOf c e; infix' c "==" et e (.str s)
  | .not (.isNull e) => isNull c e true
  | .not (.eqs (.mem e "tag") s) => return .un "!" (← bool (.eqs (.mem e "tag") s))
  | .not (.eqs e s) => do let et ← tyOf c e; infix' c "!=" et e (.str s)
  | .not (.ncmp .eq a b) => compare c "!=" a b
  | .not (.ncmp .lt a b) => compare c ">=" a b
  | .not (.ncmp .le a b) => compare c ">" a b
  | .not (.prim .natEq [a, b]) => infix' c "!=" .nat a b
  | .not (.prim .intEq [a, b]) => infix' c "!=" .int a b
  | .not (.prim .strEq [a, b]) => infix' c "!=" .str a b
  -- of whole numbers, `<` and `>=` are each other's opposite
  | .not (.prim .natLt [a, b]) => method c "Le" .nat b a
  | .not (.prim .intLt [a, b]) => method c "Le" .int b a
  | .not (.prim .natLe [a, b]) => method c "Lt" .nat b a
  | .not (.prim .intLe [a, b]) => method c "Lt" .int b a
  | .not e => return .un "!" (← bool e)
  | .and a b => return .bin "&&" (← bool a) (← expr { c.learn true a with certain := false } boolTy b)
  | .or a b => return .bin "||" (← bool a) (← expr { c.learn false a with certain := false } boolTy b)
  | .ncmp .eq a b => compare c "==" a b
  | .ncmp .lt a b => compare c "<" a b
  | .ncmp .le a b => compare c "<=" a b
  | .call f es => do
    let some (ts, _) := c.sigs.lookup f | throw s!"no function {f}"
    let some g := c.fns.lookup f | throw s!"no function {f}"
    return fnCall g (← (ts.zip es).mapM fun (t, e) => expr c t e)
  | .host f _ es => do
    let ft ← tyOf c f
    let (ts, _) := ft.uncurry
    let r : Ast.E := .call (← expr c ft f) (← (ts.zip es).mapM fun (t, e) => expr c t e) false
    -- what the host returned is checked here: a string is UTF-8, a character is one (the other types hold only their values)
    match ft.uncurry.2 with
    | .str => return fnCall "rt.HostStr" [r]
    | .char => return fnCall "rt.HostChar" [r]
    | _ => return r
  | .prim o es => op c t o es

/-- `e`, whose field is read: a pointer is followed without being told to. -/
partial def operand (c : Ctx) (e : JE) : P Ast.E := do
  if let .mem o _ := e then
    if let .data l ← tyOf c o then
      if (← c.data l).kind == .opt then
        if let .data l' ← tyOf c e then
          if (← c.data l').shape matches .struct | .pair then return ← operand c o
  expr c (← tyOf c e) e

partial def isNull (c : Ctx) (e : JE) (no : Bool) : P Ast.E := do
  let t ← tyOf c e
  if ← isChars c t then let x := methodOf (← operand c e) "IsEmpty"; return if no then .un "!" x else x
  return .bin (if no then "!=" else "==") (← expr c t e) nil

/-- A call of a generic function of rt.go, with its type arguments `ts` if Go cannot find them. `more`: the last argument is all that it holds. -/
partial def func (c : Ctx) (f : String) (as : List (Ty × JE)) (ts : List Ty) (more := false) : P Ast.E := do
  let vague ← as.anyM fun (t, e) => c.vague t e
  let targs ← if vague then ts.mapM c.go else pure []
  return .call (.name (path f) targs) (← as.mapM fun (t, e) => expr c t e) more

partial def infix' (c : Ctx) (o : String) (t : Ty) (a b : JE) : P Ast.E := return .bin o (← expr c t a) (← expr c t b)
partial def method (c : Ctx) (m : String) (t : Ty) (a b : JE) : P Ast.E := return methodOf (← expr c t a) m [← expr c t b]

/-- Two machine numbers, as `uint64` unless they have one type. -/
partial def compare (c : Ctx) (o : String) (a b : JE) : P Ast.E := do
  let isLit (e : JE) : Bool := e matches .num ..
  let lit (e : JE) : Nat := match e with | .num n _ => n | _ => 0
  let max : Ty → Nat | .u w => 2 ^ w | .char => 2 ^ 31 | _ => 0
  let side (as64 : Bool) (t : Ty) (e : JE) : P Ast.E := do
    match e with
    | .num n _ => return if !as64 && t == .char then runeLit n else .int n
    | _ => let x ← expr c t e; return if as64 && t != .u 64 then uint 64 x else x
  if isLit a && isLit b then return .bin o (uint 64 (.int (lit a))) (.int (lit b))
  let t ← tyOf c (if isLit a then b else a)
  let same : Bool ← if isLit a then pure (lit a < max t) else if isLit b then pure (lit b < max t) else pure (t == (← tyOf c b))
  let tb ← if isLit a || isLit b then pure t else tyOf c b
  return .bin o (← side (!same) t a) (← side (!same) tb b)

partial def op (c : Ctx) (t : Ty) (o : Op) (es : List JE) : P Ast.E := do
  let call (f : String) (t : Ty) (e : JE) : P Ast.E := return fnCall f [← expr c t e]
  let post (f : String) (t : Ty) (e : JE) : P Ast.E := return methodOf (← expr c t e) f
  -- Go works constants out exactly, and refuses one that does not fit
  let same (k : Bool) (x : Ast.E) : Ast.E := if k then fnCall "rt.Same" [x] else x
  let wrap (w : Nat) (s : String) (a b : JE) : P Ast.E := do
    return .bin s (same (isConst a && isConst b) (← expr c (.u w) a)) (← expr c (.u w) b)
  match o, es with
  | .natAdd, [a, b] => method c "Add" .nat a b | .intAdd, [a, b] => method c "Add" .int a b
  | .natSub, [a, b] => method c "Sub" .nat a b | .intSub, [a, b] => method c "Sub" .int a b
  | .natMul, [a, b] => method c "Mul" .nat a b | .intMul, [a, b] => method c "Mul" .int a b
  | .natDiv, [a, b] => method c "Div" .nat a b | .intDiv, [a, b] => method c "Div" .int a b
  | .natMod, [a, b] => method c "Mod" .nat a b | .intMod, [a, b] => method c "Mod" .int a b
  | .natLt, [a, b] => method c "Lt" .nat a b | .intLt, [a, b] => method c "Lt" .int a b
  | .natLe, [a, b] => method c "Le" .nat a b | .intLe, [a, b] => method c "Le" .int a b
  | .natEq, [a, b] => infix' c "==" .nat a b | .intEq, [a, b] => infix' c "==" .int a b
  | .strEq, [a, b] => infix' c "==" .str a b
  | .intOfNat, [a] => post "ToInt" .nat a
  | .intToNat, [a] => post "ToNat" .int a
  | .uOfNat w, [.big n _] => return uint w (.int (n.toNat % 2 ^ w))
  -- the low bits of a machine number
  | .uOfNat w, [.prim .charToNat [a]] => return uint w (← expr c .char a)
  | .uOfNat w, [.prim (.uToNat v) [a]] => return uint w (← expr c (.u v) a)
  | .uOfNat w, [a] => do let x ← post "Low64" .nat a; return if w == 64 then x else uint w x
  | .uToNat 64, [a] => call "rt.NatOf" (.u 64) a
  | .uToNat w, [a] => return fnCall "rt.NatOf" [uint 64 (← expr c (.u w) a)]
  | .charToNat, [a] => return fnCall "rt.NatOf" [uint 64 (← expr c .char a)]
  | .uAdd w, [a, b] => wrap w "+" a b
  | .uSub w, [a, b] => wrap w "-" a b
  | .uMul w, [a, b] => wrap w "*" a b
  | .uXor w, [a, b] => wrap w "^" a b
  | .uShr w, [a, b] => do
    let x ← expr c (.u w) a
    let y ← match b with
      | .prim (.uOfNat _) [.big n _] => pure (.int (n.toNat % 2 ^ w % w))
      | _ => return .bin ">>" (same (isConst a) x) (.bin "&" (← expr c (.u w) b) (.int (w - 1)))
    return .bin ">>" (same (isConst a) x) y
  | .strLt, [a, b] => func c "rt.StrLt" [(.str, a), (.str, b)] []
  | .strAppend, [a, b] => infix' c "+" .str a b
  | .strChars, [a] => call "rt.StrChars" .str a
  | .strOfChars, [a] => do call "rt.StrOfChars" (← listL c .char) a
  | .natRepr, [a] => post "String" .nat a
  | .charOfNat, [a] => call "rt.CharOfNat" .nat a
  | .arrEmpty t, [] => return .lit (.slice (← c.go t)) []
  | .arrSize, [a] => do call "rt.Len" (← tyOf c a) a
  | .arrGet, [a, i] => do
    let i ← match i with
      | .big n _ => pure (intLit n)
      | i => post "Int" .nat i
    return .idx (← expr c (← tyOf c a) a) i
  | .arrSet, [a, i, x] => do let e ← arrOf t; func c "rt.SetAt" [(t, a), (.nat, i), (e, x)] [e]
  | .arrPush, [a, x] => do let e ← arrOf t; func c "rt.Push" [(t, a), (e, x)] [e]
  | .listRevAppend, [a, b] => do
    let f := if ← isChars c t then "rt.ReverseChars" else "rt.Reverse"
    if b matches .null then func c f [(t, a)] [] else func c (f ++ "Onto") [(t, a), (t, b)] []
  | .arrAppend, [a, b] => func c "rt.Append" [(t, a), (t, b)] []
  | .arrSlice, [a, i, j] => func c "rt.Slice" [(t, a), (.nat, i), (.nat, j)] []
  | .arrOfList, [a] => do let e ← arrOf t; if e == .char then func c "rt.SliceOfChars" [(← listL c e, a)] [] else func c "rt.OfList" [(← listL c e, a)] [e]
  | .arrToList, [a] => do let e ← c.elem (← labelOf t); if e == .char then func c "rt.CharsOf" [(.arr e, a)] [] (more := true) else func c "rt.ToList" [(.arr e, a)] [e]
  | _, _ => throw s!"operation {opName o}"
end

/-! ## Statements -/

/-- The variables that some statements declare, with their types. -/
partial def decls (b : List JS) : List (String × Ty) := b.flatMap fun
  | .const x t _ | .decl x t => [(x, t)]
  | .block b => decls b
  | .ifS _ a b => decls a ++ decls b
  | .switch _ cs d => cs.flatMap (decls ·.2) ++ decls d
  | _ => []

/-- The names that some statements declare, not inside anything. -/
def declared (ss : List Ast.S) : List String := ss.flatMap fun | .decl xs _ | .var xs _ _ => xs | _ => []
/-- Some statements, then others: a block only if both declare some name. -/
def sequence (a b : List Ast.S) : List Ast.S := if (declared a).any (declared b).contains then .block a :: b else a ++ b
/-- `_ = e` -/
def unused (e : Ast.E) : Ast.S := .set [.id "_"] [e]

mutual
/-- Some statements, of a function that returns `r`. `last`: they end the loop's body, where `continue` says nothing. -/
partial def stmts (c : Ctx) (r : Ty) (last : Bool) (b : List JS) : P (List Ast.S) := do
  let outer ← get
  modify ({ · with before := [] })
  let ls ← stmts' c r last b
  let mine := (← get).before
  -- (a name that these statements give a copy is free again after them)
  modify ({ · with before := outer.before, temps := outer.temps })
  return mine ++ ls
partial def stmts' (c : Ctx) (r : Ty) (last : Bool) : List JS → P (List Ast.S)
  | [] => return []
  | .const x t e :: rest => do
    let s ← expr c t e
    let y ← c.name x
    -- two branches may use a name for values of two types
    let (ls, used) ← tracked x (stmts { c with tys := (x, t) :: c.tys } r last rest)
    if !used then return unused s :: ls
    let first : Ast.S ← if ← c.vague t e then pure (.var [y] (← c.go t) (some s)) else pure (.decl [y] [s])
    return first :: ls
  | .decl x t :: .block b :: rest => do
    let y ← c.name x
    let c := { c with tys := (x, t) :: c.tys }
    -- nothing follows the block that could be taken for what it declares
    let b ← stmts c r false b
    let (ls, used) ← tracked x (stmts c r last rest)
    return .var [y] (← c.go t) none :: sequence b ((if used then [] else [unused (.id y)]) ++ ls)
  | .decl .. :: _ => throw "a variable without its block"
  | .set x e :: rest => do
    let some t := c.tys.lookup x | throw x
    let s ← expr c t e
    let y : Ast.E := .id (← c.name x)
    -- `a = a` (go vet says so) is nothing: a list taken apart and put together again
    if s == y then return ← stmts c r last rest
    return .set [y] [s] :: (← stmts (c.forget x) r last rest)
  | .ret e :: _ => return [.ret [← expr c r e]]
  | .cont :: _ => return if last then [] else [.cont]
  | .block b :: rest => do
    let ls ← stmts c r false b
    return sequence ls (← stmts c r last rest)
  | .ifS q a [] :: rest => do
    let (i, p, ls) ← ifThen c r q a
    let more ← if Tree.leaves a then assuming c r last [(false, q)] rest else stmts c r last rest
    return .ifS i p ls [] :: more
  | .ifS q a b :: rest => do
    let (i, p, a) ← ifThen c r q a
    let b ← assuming c r false [(false, q)] b
    return .ifS i p a b :: (← stmts c r last rest)
  | .switch k cs d :: rest => do
    let (tagOf, kt) ← match k with
      | .mem e "tag" => do let t ← tyOf c e; pure (some e, t)
      | k => do let t ← tyOf c k; pure (none, t)
    let .data l := kt | throw "switch"
    let dt ← c.data l
    let binder ← tagOf.mapM c.nameFor
    let eq (n : String) : JE := .eqs k n
    let dl ← assuming { c with taken := binder.toList ++ c.taken } r false (cs.map fun (n, _) => (false, eq n)) d
    -- each case, its statements, and whether it uses the value as its own constructor's
    let arms ← cs.mapM fun (n, b) => do
      match tagOf, binder with
      | some e, some y =>
        let some p := pathKey e | throw "switch"
        let (ls, used) ← tracked y (stmts { c with facts := ⟨p, n, some y⟩ :: c.facts, taken := y :: c.taken } r false b)
        return (n, b, ls, used)
      | _, _ => return (n, b, ← stmts c r false b, false)
    -- cases that do what the default does are the default; cases that do the same are written together
    let arms := arms.filter fun (_, _, ls, used) => used || ls != dl
    let more ← stmts c r last rest
    match arms with
    | [] => return sequence dl more
    | [(n, b, _, _)] =>
      let (i, p, ls) ← ifThen c r (eq n) b
      if Tree.leaves b && rest.isEmpty then return .ifS i p ls [] :: dl
      return .ifS i p ls dl :: more
    | _ =>
      let groups := arms.foldl (init := ([] : List (List String × List Ast.S × Bool))) fun gs (n, _, ls, used) =>
        if !used && gs.any (fun g => !g.2.2 && g.2.1 == ls) then gs.map fun g => if !g.2.2 && g.2.1 == ls then (g.1 ++ [n], g.2) else g
        else gs ++ [([n], ls, used)]
      let sw : Ast.S ← match tagOf, binder with
        | some e, some y => return .typeSwitch (if arms.any (·.2.2.2) then some y else none) (← expr c kt e) (groups.map fun (ns, ls, _) => (ns.map (c.made l dt <| exported ·), ls)) (some dl) :: more
        | _, _ => pure (.switch (some (← expr c kt k)) (groups.map fun (ns, ls, _) => (ns.map fun n => .name (path (dt.base ++ exported n)) [], ls)) (some dl))
      return sw :: more

/-- What `if` has before its `{`, and `a`; a value whose constructor `q` tests is named as that constructor's. -/
partial def ifThen (c : Ctx) (r : Ty) (q : JE) (a : List JS) : P (Option Ast.S × Ast.E × List Ast.S) := do
  if let .eqs (.mem e "tag") n := q then
    let .data l ← tyOf c e | throw "tag"
    let d ← c.data l
    if (c.known d e).isNone then
      let y ← c.nameFor e
      let some p := pathKey e | throw "tag"
      let s ← expr c (.data l) e
      let (ls, used) ← tracked y (stmts { c with facts := ⟨p, n, some y⟩ :: c.facts, taken := y :: c.taken } r false a)
      return (some (.decl [if used then y else "_", "ok"] [.is s (c.made l d (exported n))]), .id "ok", ls)
  return (none, ← expr c boolTy q, ← assuming c r false [(true, q)] a)

/-- `b`, where each of `qs` is what it says: values whose constructors that settles get a name first. -/
partial def assuming (c : Ctx) (r : Ty) (last : Bool) (qs : List (Bool × JE)) (b : List JS) : P (List Ast.S) := do
  let c' := qs.foldl (fun c (v, q) => c.learn v q) c
  let paths := (qs.flatMap fun (v, q) => let s := says v q; s.1 ++ s.2).map (·.1)
  let rec go (c' : Ctx) (seen : List String) : List JE → P (List Ast.S)
    | [] => stmts c' r last b
    | e :: es => do
      let some p := pathKey e | go c' seen es
      if seen.contains p then return ← go c' seen es
      let .data l ← tyOf c e | go c' seen es
      let d ← c.data l
      if (c.known d e).isSome then return ← go c' (p :: seen) es
      let some k := c'.known d e | go c' (p :: seen) es
      let y ← c'.nameFor e
      let (ls, used) ← tracked y (go { c' with facts := ⟨p, k.ctor, some y⟩ :: c'.facts, taken := y :: c'.taken } (p :: seen) es)
      if !used then return ls
      return .decl [y] [.is (← expr c (.data l) e) (c.made l d (exported k.ctor))] :: ls
  go c' [] paths
end

/-! ## Types -/

/-- What a type of a user's is called. `core`: in its form with Lean's lists, where the host has another. -/
def userName (L : Links) (c : Name) (core : Bool) : String := L.named c (exported c.getString! ++ if core then "Core" else "")
partial def goType (L : Links) (t : Expr) (mirrors : List Name := []) : MetaM Ast.Ty := do
  let t ← whnfR (noId t)
  let sub (t : Expr) := goType L t mirrors
  if t.isForall then
    return ← forallTelescope t fun xs b => do return .func (← xs.toList.mapM fun x => do sub (← inferType x)) [← sub b]
  let args := t.getAppArgs
  let rt (n : String) (as : List Expr) : MetaM Ast.Ty := return .app ["rt", n] (← as.mapM sub)
  match t.getAppFn.constName? with
  | some ``Nat => rt "Nat" [] | some ``Int => rt "Int" []
  | some ``UInt64 => return .name "uint64" | some ``UInt32 => return .name "uint32"
  | some ``UInt16 => return .name "uint16" | some ``UInt8 => return .name "uint8"
  | some ``Char => return .name "rune" | some ``String => return .name "string" | some ``Bool => return .name "bool"
  | some ``List => if (← whnfR args[0]!).isConstOf ``Char then rt "Chars" [] else return .ptr (← rt "List" [args[0]!])
  | some ``Array => return .slice (← sub args[0]!)
  | some ``Option => return .ptr (← sub args[0]!)
  | some ``Prod => rt "Pair" [args[0]!, args[1]!]
  | some ``Map => return .ptr (← rt "Map" [args[0]!, args[1]!])
  | some ``Set => rt "Set" [args[0]!]
  | some c => return .app (path (userName L c (mirrors.contains c))) (← (← typeArgs t).mapM sub)
  | none =>
    if let .fvar x := t then return .name (← TypeParams.name .unused x)
    throwError "no Go type for{indentExpr t}"

/-- As `Leanto.Backend.cfgOf`; every option is `nil` or a pointer, and Go has neither `c ? a : b` nor a copy with changes. -/
def cfgOf (st : St) (wrapped : List String := []) : Cfg where
  D := st.types.toList.map fun t => (t.label, ⟨if t.lean.isAppOf ``Option then .nul else shapeOf t, t.ctors⟩)
  S := st.fns.toList.map fun f => ((if wrapped.contains f.name then f.name ++ "Core" else f.name), f.sig)
  forms := false

/-- A field of the type `c` that has a list of one of `c`'s parameters in it which is `Char` in `args`. -/
def charsIn (c : Name) (args : Array Expr) : MetaM (Option Name) := do
  let some (.inductInfo iv) := (← getEnv).find? c | return none
  let chars ← (args.extract 0 iv.numParams).mapM fun a => return (← whnfR a).isConstOf ``Char
  unless chars.contains true do return none
  iv.ctors.findSomeM? fun cn => do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => (ys.toList.drop iv.numParams).findSomeM? fun y => do
      let has := ((← inferType y).find? fun s => s.isAppOfArity ``List 1 && (ys.toList.zip chars.toList).any fun (p, is) => is && s.appArg! == p).isSome
      if has then return some (← y.fvarId!.getUserName) else return none

/-- What the proofs know of a type, and the type in Go. -/
def dataOf (L : Links) (t : TyInfo) (s : Shape) (mirrors : List Name := []) : MetaM (Data × Ast.Ty) := do
  let e ← whnfR (noId t.lean)
  let ofChars ← if e.isAppOf ``List then (do pure ((← whnfR e.appArg!).isConstOf ``Char)) else pure false
  let (base, kind) : String × Kind := match e.getAppFn.constName? with
    | some ``List => ("rt.List", if ofChars then .chars else .list) | some ``Option => ("rt.Some", .opt) | some ``Map => ("rt.Map", .map)
    | some ``Set => ("rt.Set", .set) | some ``Prod => ("rt.Pair", .pair)
    | some c => (userName L c (mirrors.contains c), .user) | none => ("?", .user)
  if kind == .user then if let some c := e.getAppFn.constName? then
    if let some f ← charsIn c e.getAppArgs then
      throwError "in Go a list of characters is a type of its own, and {c}'s field `{f}` is a list of whatever {c} is of: it can't be of `Char` there. Use a `String`, or a type of your own for the list"
  return ({ kind, shape := s, base, args := "", ctors := t.ctors }, ← goType L e mirrors)

/-- The Go declarations of a user's type, which has the comment `doc`. -/
def declType (L : Links) (st : St) (c : Name) (mirrors : List Name := []) : MetaM (List Ast.Item) := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  let some ti := st.types.find? (·.lean.isAppOf c) | return []
  let doc ← docOf c
  let ps ← TypeParams.params .unused c iv
  let n := userName L c (mirrors.contains c)
  let ctors ← iv.ctors.zip ti.ctors |>.mapM fun (cn, (name, fs)) => do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let ts ← (← Leanto.Frontend.dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do goType L (← inferType y) mirrors
      distinct s!"{n}.{name}" (fs.map (exported ·.1))
      return (exported name, (fs.zip ts).map fun ((f, _), t) => ({ name := exported f, type := t } : Ast.Field))
  match shapeOf ti with
  | .enum => return [.enum doc n (ctors.map (n ++ ·.1))]
  | .struct => return [.struct doc n ps ctors.head!.2]
  | _ =>
    let is := "is" ++ n
    let args := ps.map Ast.Ty.name
    return .iface (doc ++ [s!"{n} is one of {", ".intercalate (ctors.map (n ++ ·.1))}."]) n ps is :: ctors.map (fun (c, fs) => .struct [] (n ++ c) ps fs) ++
      ctors.map fun (c, _) => .fn { recv := some ("", .app [n ++ c] args), name := is, params := args.map (("", ·)), rets := [], body := [] }

/-! ## Host-shaped boundaries (see Backend/Boundary.lean) -/

partial def mentionsListGo (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : Bool :=
  let rec go (seen : List String) (t : Ty) : Bool :=
    match t with
    | .arr α => go seen α
    | .data l =>
      if (l.splitOn "<").head? == some "List" then
        match elemTyB st all l 0 with
        | .char => false
        | α => true || go seen α
      else if mirrors.contains l then true
      else
        (mentionedB st all l).any fun ft => !(seen.contains l) && go (l :: seen) ft
    | _ => false
  go [] t

def needsConvGo (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : Bool :=
  mentionsListGo st all mirrors t

partial def mirrorLabelsGo (st : St) (all : List Ty) (sigs : List Ty) : List String :=
  let reach := (walkMentionedB st all [] sigs).filterMap fun t => match t with
    | .data l => if l == "Bool" || (l.splitOn "<").length > 1 then none else some l
    | _ => none
  let rec fix (fuel : Nat) (mirrors : List String) : List String :=
    if fuel == 0 then mirrors
    else
      let add := reach.filter fun l =>
        if mirrors.contains l then false
        else
          (mentionedB st all l).any (mentionsListGo st all mirrors)
      if add.isEmpty then mirrors else fix (fuel - 1) (mirrors ++ add)
  fix (reach.length + 1) []

/-- What is done with each function, given its proved tree. -/
abbrev Look := Check.World → String → JFn → Ast.Fn → MetaM Unit
/-- The module's file, and each exported function's public name. `Gen`'s schema uses the same list. `look` sees each function. -/
def moduleText (st : St) (roots : List Name) (package : String) (goModule : String := "leanto") (look : Look := fun _ _ _ _ => pure ()) (L : Links := {}) :
    MetaM (GoFile × List (String × String × List String)) := do
  -- Except is not mirrored: its generic types hold host values as well as core ones
  let plan ← plan st roots (cfgOf st) (generic := (· != ``Except)) (labels := mirrorLabelsGo) (converts := needsConvGo)
  let mirrorNamesB := plan.mirrorNames; let convB := plan.wrapped; let cfg := plan.cfg; let js := plan.js
  let types ← usedTypes st
  let ds ← types.toList.mapM fun c => declType L st c mirrorNamesB
  let names := ds.map fun is => is.flatMap (·.declares)
  let typeNames := names.flatten
  distinctTypes (types.toList.zip names)
  let notVars := typeNames ++ L.imports.map (·.1)
  let words := reserved ++ notVars
  let known ← st.types.toList.zip cfg.D |>.mapM fun (t, (l, d)) => return (l, ← dataOf L t d.shape mirrorNamesB)
  let data := ("Bool", ({ kind := .bool, shape := .bool, base := "bool", args := "", ctors := boolDef.ctors } : Data)) :: known.map fun (l, d, _) => (l, d)
  let full := ("Bool", Ast.Ty.name "bool") :: known.map fun (l, _, t) => (l, t)
  let isRoot := isRoot st roots
  -- what the host's arguments have to be asked about; a function with such an argument gets a wrapper that asks
  let hostFn (f : Fn) : Fn := ((st.twins.lookup f.name).bind fun tw => st.fns.toList.find? (·.name == tw)).getD f
  let hostSig (f : Fn) : List Ty := (hostFn f).sig.1
  let W : Tree.W := ⟨.of data, exported, exported, .of [], .of []⟩
  let checked := Tree.toCheck W (walkTysB st ((st.fns.toList.filter fun f => isRoot f && !st.omitFns.contains f.name).flatMap fun f => hostSig f))
  let wrappedB : List String := (st.fns.toList.filter fun f => convB.contains f.name ||
    isRoot f && (hostSig f).any fun t => (Tree.ask (checked.map (·, "")) t Tree.vX).isSome).map (·.name)
  let mut fns : List (String × String) := []
  for f in st.fns do
    let n := if isRoot f && !wrappedB.contains f.name then exported f.name else if wrappedB.contains f.name then exported f.name ++ "Core" else uncap (camel f.name)
    -- (`v` and `i`: the variables of the functions that check the arguments)
    fns := fns ++ [(f.name, (L.fns.lookup f.name).getD (freeName (words ++ fns.map (·.2) ++ (if checked.isEmpty then [] else ["v", "i"])) n))]
  let pubB := (st.fns.toList.filter fun f => wrappedB.contains f.name).foldl (fun acc f =>
    acc ++ [(f.name, freeName (words ++ fns.map (·.2) ++ acc.map (·.2)) (exported f.name))]) []
  let checkers : Tree.Checkers := checked.foldl (init := []) fun (T : List (Ty × String)) t =>
    T ++ [(t, freeName (words ++ fns.map (·.2) ++ pubB.map (·.2) ++ T.map (·.2) ++ ["v", "i"]) ("is" ++ TypeScript.checkedName t.key))]
  let goTy (t : Ty) : MetaM Ast.Ty := match (Ctx.go { types := data, sigs := cfg.S, fns, full } t).run {} with | .ok (t, _) => pure t | .error e => throwError e
  let inText (t : Ty) : String := match (Ctx.go { types := data, sigs := cfg.S, fns, full } t).run {} with | .ok (t, _) => t.text | .error _ => "?"
  let globals := notVars ++ fns.map (·.2) ++ checkers.map (·.2)
  let world : Check.World := { types := data, sigs := cfg.S, fns, field := exported, used := reserved ++ globals, checkers
                               wraps := st.fns.toList.filterMap fun f => do
                                 return (← pubB.lookup f.name, ← fns.lookup ((st.twins.lookup f.name).getD f.name), hostSig f) }
  let mut out : List Ast.Item := ds.flatten
  -- a twin whose function Go does not wrap (a list of characters is `rt.Chars` on both sides)
  let idle := st.twins.filterMap fun (o, tw) => if wrappedB.contains o then none else some tw
  for (f, (_, fn)) in (st.fns.toList.zip js).filter (fun (f, _) => !st.omitFns.contains f.name && !idle.contains f.name) do
    let some (ts, r) := cfg.S.lookup f.name | throwError f.name
    let some n := fns.lookup f.name | throwError f.name
    let tys := fn.params.zip ts ++ decls fn.body
    let mut locals : List (String × String) := []
    for (x, _) in tys do
      unless locals.any (·.1 == x) do
        locals := locals ++ [(x, freeName (reserved ++ globals ++ locals.map (·.2)) x)]
    let c : Ctx := { types := data, sigs := cfg.S, fns, tys, locals, full, taken := globals ++ locals.map (·.2) }
    let whole : P Ast.Fn := do
      let body ← stmts c r fn.loop fn.body
      return { name := n, params := ← (fn.params.zip ts).mapM fun (p, t) => return (← c.name p, ← c.go t), rets := [← c.go r]
               body := if fn.loop then [.forS none none none body] else body }
    match whole.run {} with
    | .ok (g, _) =>
      look world f.name fn g
      match pubB.lookup f.name with
      | none => out := out ++ [.fn { g with doc := ← fnDoc st roots f }]
      | some pubN =>
        -- a function with a host twin (proved, over slices) is called by way of it
        let ps := fn.params.map fun p => (locals.lookup p).getD p
        let ret : X := .call (.id (((st.twins.lookup f.name).bind (fns.lookup ·)).getD n)) (ps.map .id)
        let body := Tree.guarded checkers (.ret ret) (fun p t => s!"{pubN}: {p}: expected {Tree.inWords W inText 4 t}") (ps.zip (hostSig f))
        out := out ++ [.fn { g with doc := [if body.length > 1 then s!"{n} is {pubN}, without the checks of its arguments." else s!"{n} is {pubN}, on rt's lists."] },
          -- (the types are those of the function that it calls: a list of characters is `[]rune` there, and `rt.Chars` in the core)
          .fn { doc := ← fnDoc st roots f, name := pubN, params := ← (ps.zip (hostSig f)).mapM fun (p, t) => return (p, ← goTy t), rets := [← goTy (hostFn f).sig.2]
                body := body.map (Ast.S.ofX []) }]
    | .error e => throwError "{f.name}: {e}"
  for (t, n) in checkers do
    let some b := Tree.checkBody W checkers t | throwError "leanto can't check that something is a {t.key}"
    let ty ← goTy t
    out := out ++ [.fn { doc := [s!"{n} tells whether v is {Tree.inWords W inText 4 t}."], name := n, params := [("v", ty)], rets := [.name "bool"]
                         body := b.map (Ast.S.ofX (match ty with | .app _ as | .ptr (.app _ as) => as | _ => [])) }]
  let named := (Ast.namesOf out).paths
  let pub := (st.fns.toList.filter isRoot).map fun f => (f.name, ((pubB.lookup f.name) <|> (fns.lookup f.name)).get!, List.replicate f.sig.1.length "value")
  return ({ package, rt := goModule ++ "/rt", imports := L.imports.filter fun (g, _) => named.any (·.head? == some g), items := out }, pub)

open Elab Command in
/-- `#small_go "file.go" f g`: prove `f`, `g` and what they call, Lean to Go, and write the Go. -/
elab "#small_go " file:str ids:ident+ : command => liftTermElabM <| (withTheReader Core.Context ({ · with maxHeartbeats := 2000000 * 1000 }) : TermElabM Unit → TermElabM Unit) do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let base := roots.head! ++ `goModule
  let (st, all) ← HostTwin.translateWith base roots false
  let path : System.FilePath := file.getString
  let (file, _) ← moduleText st roots (path.fileStem.getD "generated")
  proveAll base st false
  let thms ← proveLang ``goLang ``goOK `golang (cfgOf st) base st all
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path file.text
  logInfo m!"proved from Lean to Go, {st.fns.size} functions: {thms}"

end Leanto.Backend.Go
