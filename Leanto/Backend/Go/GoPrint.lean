import Leanto.Backend.Go.GoChecks
import Leanto.Backend.TypeScript.TSPrint
import Leanto.Backend.Go.GoOps
import Leanto.Backend.Check.World
import Leanto.Backend.Go.GoRead
/-!
# The same trees to Go text, and modules

The trees of Leanto/Verification/JS.lean, with Go's operations (Leanto/Backend/Go/GoOps.lean). The text is the Go that
does what the tree means, which gen proves of every file that it writes (GoText.lean):

* `null` and an object of fields (`Shape.nul`: a list, a map, an option) are `nil` and a pointer;
* a list of characters is an `rt.Chars`, whose fields are read with `Head()` and `Tail()`;
* an object with a `tag` (`Shape.union`) is an interface value that holds a struct per constructor,
  and what reads a field of it first asserts which one it is, which an enclosing test has settled;
* a constructor's name (`Shape.enum`) is a named constant.

Go needs to know types where JavaScript does not, so the printer works them out as it goes.
-/
namespace Leanto.Backend.Go
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS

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

def quote (s : String) : String :=
  let hex (n : Nat) : String := let h := String.ofList (Nat.toDigits 16 n); "".pushn '0' (8 - h.length) ++ h
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n" else if c == '\t' then "\\t"
    else if 32 ≤ c.toNat && c.toNat < 127 then c.toString else "\\U" ++ hex c.toNat) ++ "\""
def runeLit (n : Nat) : String :=
  if n == 39 then "'\\''" else if n == 92 then "'\\\\'"
  else if 32 ≤ n && n < 127 then s!"'{Char.ofNat n}'" else s!"rune({n})"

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

structure Out where
  /-- the variables that the text uses -/
  used : List String := []
  /-- lines to go before the statement being written -/
  before : List String := []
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

def arrOf : Ty → P Ty | .arr t => pure t | _ => throw "not an array"
def labelOf : Ty → P String | .data l => pure l | _ => throw "no constructors"
def Ctx.data (c : Ctx) (l : String) : P Data :=
  match c.types.lookup l with | some d => pure d | none => throw s!"no Go type for {l}"
partial def Ctx.go (c : Ctx) : Ty → P String
  | t@(.fn ..) => do
    let (as, r) := t.uncurry
    return s!"func({", ".intercalate (← as.mapM c.go)}) {← c.go r}"
  | .nat => pure "rt.Nat" | .int => pure "rt.Int" | .str => pure "string" | .char => pure "rune"
  | .u w => pure s!"uint{w}"
  | .arr t => return "[]" ++ (← c.go t)
  | .data l => return (← c.data l).text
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
  | _ => throw "no type"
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

/-! ### Spaces around binary operators, as gofmt puts them

gofmt leaves out the spaces around some binary operators, by where the expression is
(go/printer's `binaryExpr`, `cutoff` and `walkBinary`). Expressions are written with
markers, which `spaced` replaces once the function is whole: around a binary
expression and its operator, around the arguments of a call that has more than one,
around parentheses, and around the elements of a composite literal. A string literal
has no control characters (`quote`), so no marker is ever part of one. -/

def mBin : Char := '\x01'
def mOp : Char := '\x02'
def mRight : Char := '\x03'
def mEnd : Char := '\x04'
def mArgs : Char := '\x05'
def mArgsEnd : Char := '\x06'
def mParen : Char := '\x0e'
def mParenEnd : Char := '\x0f'
def mElems : Char := '\x10'
def mElemsEnd : Char := '\x11'

/-- `l o r`, the operator's spaces left to `spaced`. -/
def bin (o l r : String) : String := s!"{mBin}{o}{mOp}{l}{mRight}{r}{mEnd}"
/-- The arguments of a call: with more than one, the expressions in them are deeper. -/
def args (as : List String) : String :=
  if as.length > 1 then s!"{mArgs}{", ".intercalate as}{mArgsEnd}" else ", ".intercalate as

/-- `x`, in parentheses if its precedence is below `want` (the other printers use it too). -/
def paren (want : Nat) (x : String × Nat) : String := if x.2 < want then s!"({x.1})" else x.1
/-- `paren`, marked for `spaced`. -/
def gparen (want : Nat) (x : String × Nat) : String := if x.2 < want then s!"{mParen}({x.1}){mParenEnd}" else x.1

/-- Text with markers, read. -/
inductive Marked where
  | text (s : String)
  | seq (parts : Array Marked)
  | bin (o : String) (l r : Marked)
  | args (x : Marked)
  | paren (x : Marked)
  | elems (x : Marked)
  deriving Inhabited

/-- The text up to `stop`, and what follows it. -/
partial def Marked.read (cs : List Char) (stop : Char) : Marked × List Char :=
  let rec go (cs : List Char) (acc : Array Marked) (txt : String) : Marked × List Char :=
    let acc := if txt.isEmpty then acc else acc.push (.text txt)
    let done : Marked := if acc.size == 1 then acc[0]! else .seq acc
    match cs with
    | [] => (done, [])
    | c :: r =>
      if c == stop then (done, r)
      else if c == mBin then
        let (o, r) := (r.takeWhile (· != mOp), (r.dropWhile (· != mOp)).drop 1)
        let (l, r) := Marked.read r mRight
        let (x, r) := Marked.read r mEnd
        go r (acc.push (.bin (String.ofList o) l x)) ""
      else if c == mArgs then let (x, r) := Marked.read r mArgsEnd; go r (acc.push (.args x)) ""
      else if c == mParen then let (x, r) := Marked.read r mParenEnd; go r (acc.push (.paren x)) ""
      else if c == mElems then let (x, r) := Marked.read r mElemsEnd; go r (acc.push (.elems x)) ""
      else
        let (t, r) := (cs.takeWhile fun c => !(c == stop || c == mBin || c == mArgs || c == mParen || c == mElems),
                       cs.dropWhile fun c => !(c == stop || c == mBin || c == mArgs || c == mParen || c == mElems))
        go r acc (txt ++ String.ofList t)
  go cs #[] ""

def precOf : String → Nat
  | "||" => 1 | "&&" => 2
  | "==" | "!=" | "<" | "<=" | ">" | ">=" => 3
  | "+" | "-" | "|" | "^" => 4
  | _ => 5

partial def Marked.first : Marked → Option Char
  | .text s => s.toList.head?
  | .seq ps => ps.toList.findSome? Marked.first
  | .bin _ l _ => l.first
  | .args x | .elems x => x.first
  | .paren _ => some '('

/-- go/printer's `walkBinary`: whether there are operators of precedence 4 and 5, and a
precedence that keeps the spaces (as in `x - -y` or `x / *p`). -/
partial def walkBinary : Marked → Bool × Bool × Nat
  | .bin o l r =>
    let p := precOf o
    let (h4, h5, m) := (p == 4, p == 5, 0)
    let (h4, h5, m) := match l with
      | .bin o' .. => if precOf o' < p then (h4, h5, m) else
        let (a, b, n) := walkBinary l; (h4 || a, h5 || b, max m n)
      | _ => (h4, h5, m)
    match r with
    | .bin o' .. => if precOf o' ≤ p then (h4, h5, m) else
      let (a, b, n) := walkBinary r; (h4 || a, h5 || b, max m n)
    | _ =>
      match o, r.first with
      | "/", some '*' | "&", some '&' | "&", some '^' => (h4, h5, 5)
      | "+", some '+' | "-", some '-' => (h4, h5, max m 4)
      | _, _ => (h4, h5, m)
  | _ => (false, false, 0)

def cutoff (e : Marked) (depth : Nat) : Nat :=
  let (h4, h5, m) := walkBinary e
  if m > 0 then m + 1
  else if h4 && h5 then (if depth == 1 then 5 else 4)
  else if depth == 1 then 6 else 4

/-- The text, spaced as go/printer spaces it at `depth`. -/
partial def Marked.render (depth : Nat) : Marked → String
  | .text s => s
  | .seq ps => String.join (ps.toList.map (Marked.render depth))
  | .args x => x.render (depth + 1)
  | .paren x => x.render (if depth > 1 then depth - 1 else 1)
  | .elems x => x.render 1
  | e@(.bin o l r) =>
    let p := precOf o
    let blank := p < cutoff e depth
    let ld := match l with | .bin o' .. => if precOf o' == p then depth else depth + 1 | _ => depth + 1
    let op := if blank then s!" {o} " else o
    l.render ld ++ op ++ r.render (depth + 1)

/-- A doc comment's bulleted lists as gofmt writes them: `  - item`, its next lines under the
item's text. -/
def goDocLists (ls : List String) : List String :=
  let bullet (l : String) : Bool := l.startsWith "* " || l.startsWith "- " || l.startsWith "+ "
  (ls.foldl (fun (acc, inList) l =>
    if bullet l then (acc.push ("  - " ++ (String.ofList ((l.toList.drop 2).dropWhile (· == ' ')))), true)
    else if inList && l.startsWith " " then (acc.push ("    " ++ String.ofList (l.toList.dropWhile (· == ' '))), true)
    else (acc.push l, false)) (#[], false)).1.toList

/-- Go text with markers, as gofmt spaces it. -/
def spaced (s : String) : String := ((Marked.read s.toList '\x00').1).render 1
def indentMore (s : String) : String := s.replace "\n" "\n\t"
/-- Rows with their second parts below each other. -/
def align (rows : List (String × String)) : List String :=
  let n := (rows.map (·.1.length)).foldl max 0
  rows.map fun (a, b) => a ++ "".pushn ' ' (n + 1 - a.length) ++ b

/-- `head{a, b}`, on one line if that is not long. -/
def braces (head : String) (parts : List (String × String)) : String :=
  let one := s!"{head}\{{", ".intercalate (parts.map fun (a, b) => a ++ " " ++ b)}}"
  if (spaced one).length ≤ 100 && !one.contains '\n' then
    s!"{head}\{{mElems}{", ".intercalate (parts.map fun (a, b) => a ++ " " ++ b)}{mElemsEnd}}"
  else head ++ "{\n" ++ String.join ((align parts).map fun p => "\t" ++ mElems.toString ++ indentMore p ++ mElemsEnd.toString ++ ",\n") ++ "}"

/-- Go cannot tell the type of this text: it is `nil`, or the struct of one constructor. -/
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
/-- The text of `e`, a value of type `t`, and how tightly it binds: 7 for an operand, 6 for a unary operator. -/
partial def expr (c : Ctx) (t : Ty) (e : JE) : P (String × Nat) := do
  let bool (e : JE) : P (String × Nat) := expr c boolTy e
  let neg (s : String × Nat) : String × Nat := (s!"!{gparen 6 s}", 6)
  match e with
  | .var x => use x; return (← c.name x, 7)
  | .big i true =>
    if i.toNat < 2 ^ 64 then return (s!"rt.NatOf({i})", 7) else return (s!"rt.NatFromString(\"{i}\")", 7)
  | .big i false =>
    if -(2 ^ 63) ≤ i ∧ i < 2 ^ 63 then return (s!"rt.IntOf({i})", 7) else return (s!"rt.IntFromString(\"{i}\")", 7)
  | .num n _ => return (runeLit n, 7)
  | .str s => match t with
    | .data l => return ((← c.data l).base ++ exported s, 7)
    | _ => return (quote s, 7)
  | .bool b => return (toString b, 7)
  | .null => return (if ← isChars c t then "rt.Chars{}" else "nil", 7)
  | .obj fs es => do
    let .data l := t | throw "an object of no type"
    let d ← c.data l
    let build (head ctor : String) (fs : List String) (es : List JE) : P (String × Nat) := do
      let some ts := d.ctors.lookup ctor | throw s!"{l} has no constructor {ctor}"
      let parts ← (fs.zip es).mapM fun (f, e) => do
        let some t := ts.lookup f | throw s!"{l} has no field {f}"
        return (exported f ++ ":", (← expr c t e).1)
      return (braces head parts, 7)
    if d.kind == .opt then
      -- an option made of what another holds is that one
      if let [.mem o _] := es then if (← try? c o) == some t then return ← expr c t o
    if let (.struct, [(_, ts)], some e, true) := (d.shape, d.ctors, copyOf fs es, c.certain) then
      if (← try? c e) == some t then
        let new := (fs.zip es).filter fun (f, e') => match e' with
          | .mem e'' g => !(f == g && pathKey e == pathKey e'')
          | _ => true
        if new.isEmpty then return ← expr c t e
        let x := (← expr c t e).1
        let xs ← new.mapM fun (f, e) => do
          let some t := ts.lookup f | throw s!"{l} has no field {f}"
          return (exported f, (← expr c t e).1)
        -- (the copy's name is one that none of these used)
        let y ← c.nameFor e
        let ls := s!"{y} := {x}" :: xs.flatMap fun (f, x) => (s!"{y}.{f} = {x}").splitOn "\n"
        modify fun s => { s with before := s.before ++ ls, temps := y :: s.temps }
        return (y, 7)
    match d.shape, d.ctors, es with
    | .union, _, .str k :: es => build (d.ctor k) k (fs.drop 1) es
    | .struct, [(k, _)], _ => build (d.base ++ d.args) k fs es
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
        | [(_, a), (_, b)], [x, y] =>
          if y matches .null then func c "rt.Cons" [(a, x), (b, y)] [a] else func c "rt.Cons" [(a, x), (b, y)] [a]
        | _, _ => throw l
      else let (s, _) ← build ("&" ++ d.base ++ d.args) k fs es; return (s, 6)
    | _, _, _ => throw s!"an object of type {l}"
  | .arr es => do
    let .data l := t | throw "a pair of no type"
    match (← c.data l).ctors, es with
    | [(_, [(_, a), (_, b)])], [x, y] => func c "rt.PairOf" [(a, x), (b, y)] [a, b]
    | _, _ => throw s!"a pair of type {l}"
  | .spread .. | .cond .. => throw "a form that Go has not"
  | .mem e f => do
    let (d, ctor, _) ← field c e f
    if d.kind == .opt then return (s!"*{gparen 6 (← expr c t e)}", 6)
    if d.kind == .chars then return (s!"{gparen 7 (← operand c e)}.{exported f}()", 7)
    if d.shape == .union then
      if let some ⟨_, _, some y⟩ := c.known d e then use y; return (s!"{y}.{exported f}", 7)
      return (s!"{gparen 7 (← operand c e)}.({d.ctor ctor}).{exported f}", 7)
    return (s!"{gparen 7 (← operand c e)}.{exported f}", 7)
  | .idx e i => return (s!"{gparen 7 (← operand c e)}.{if i == 0 then "A" else "B"}", 7)
  | .isNull e => do
    if ← isChars c (← tyOf c e) then return (s!"{gparen 7 (← operand c e)}.IsEmpty()", 7)
    return (bin "==" (gparen 4 (← expr c (← tyOf c e) e)) "nil", 3)
  | .eqs (.mem e "tag") s => do
    let et ← tyOf c e
    let .data l := et | throw "tag"
    let d ← c.data l
    if let some k := c.known d e then return (toString (k.ctor == s), 7)
    return (s!"rt.Is[{d.ctor s}]({(← expr c et e).1})", 7)
  | .eqs e s => do
    let et ← tyOf c e
    return (bin "==" (gparen 4 (← expr c et e)) (← expr c et (.str s)).1, 3)
  | .not (.isNull e) => do
    if ← isChars c (← tyOf c e) then return neg (← bool (.isNull e))
    return (bin "!=" (gparen 4 (← expr c (← tyOf c e) e)) "nil", 3)
  | .not (.eqs (.mem e "tag") s) => return neg (← bool (.eqs (.mem e "tag") s))
  | .not (.eqs e s) => do
    let et ← tyOf c e
    return (bin "!=" (gparen 4 (← expr c et e)) (← expr c et (.str s)).1, 3)
  | .not (.ncmp .eq a b) => compare c "!=" a b
  | .not (.ncmp .lt a b) => compare c ">=" a b
  | .not (.ncmp .le a b) => compare c ">" a b
  | .not (.prim .natEq [a, b]) => infix' c "!=" 3 .nat a b
  | .not (.prim .intEq [a, b]) => infix' c "!=" 3 .int a b
  | .not (.prim .strEq [a, b]) => infix' c "!=" 3 .str a b
  -- of whole numbers, `<` and `>=` are each other's opposite
  | .not (.prim .natLt [a, b]) => method c "Le" .nat b a
  | .not (.prim .intLt [a, b]) => method c "Le" .int b a
  | .not (.prim .natLe [a, b]) => method c "Lt" .nat b a
  | .not (.prim .intLe [a, b]) => method c "Lt" .int b a
  | .not e => return neg (← bool e)
  | .and a b => return (bin "&&" (gparen 2 (← bool a)) (gparen 3 (← expr { c.learn true a with certain := false } boolTy b)), 2)
  | .or a b => return (bin "||" (gparen 1 (← bool a)) (gparen 2 (← expr { c.learn false a with certain := false } boolTy b)), 1)
  | .ncmp .eq a b => compare c "==" a b
  | .ncmp .lt a b => compare c "<" a b
  | .ncmp .le a b => compare c "<=" a b
  | .call f es => do
    let some (ts, _) := c.sigs.lookup f | throw s!"no function {f}"
    let some g := c.fns.lookup f | throw s!"no function {f}"
    let as ← (ts.zip es).mapM fun (t, e) => return (← expr c t e).1
    return (s!"{g}({args as})", 7)
  | .host f _ es => do
    let ft ← tyOf c f
    let (ts, _) := ft.uncurry
    let fs ← expr c ft f
    let as ← (ts.zip es).mapM fun (t, e) => return (← expr c t e).1
    let r := s!"{gparen 7 fs}({args as})"
    -- what the host returned is checked here: a string is UTF-8, a character is one (the other types hold only their values)
    match ft.uncurry.2 with
    | .str => return (s!"rt.HostStr({r})", 7)
    | .char => return (s!"rt.HostChar({r})", 7)
    | _ => return (r, 7)
  | .prim o es => op c t o es

/-- `e`, whose field is read: a pointer is followed without being told to. -/
partial def operand (c : Ctx) (e : JE) : P (String × Nat) := do
  if let .mem o _ := e then
    if let .data l ← tyOf c o then
      if (← c.data l).kind == .opt then
        if let .data l' ← tyOf c e then
          if (← c.data l').shape matches .struct | .pair then return ← operand c o
  expr c (← tyOf c e) e

/-- A call of a generic function of rt.go, with its type arguments `ts` if Go cannot find them. -/
partial def func (c : Ctx) (f : String) (as : List (Ty × JE)) (ts : List Ty) (more := "") : P (String × Nat) := do
  let vague ← as.anyM fun (t, e) => c.vague t e
  let targs ← if vague then ts.mapM c.go else pure []
  let targs := if targs.isEmpty then "" else s!"[{", ".intercalate targs}]"
  let as ← as.mapM fun (t, e) => return (← expr c t e).1
  return (s!"{f}{targs}({args as}{more})", 7)

partial def infix' (c : Ctx) (o : String) (p : Nat) (t : Ty) (a b : JE) : P (String × Nat) :=
  return (bin o (gparen p (← expr c t a)) (gparen (p + 1) (← expr c t b)), p)
partial def method (c : Ctx) (m : String) (t : Ty) (a b : JE) : P (String × Nat) :=
  return (s!"{gparen 7 (← expr c t a)}.{m}({(← expr c t b).1})", 7)

/-- Two machine numbers, as `uint64` unless they have one type. -/
partial def compare (c : Ctx) (o : String) (a b : JE) : P (String × Nat) := do
  let isLit (e : JE) : Bool := e matches .num ..
  let lit (e : JE) : Nat := match e with | .num n _ => n | _ => 0
  let max : Ty → Nat | .u w => 2 ^ w | .char => 2 ^ 31 | _ => 0
  let side (as64 : Bool) (t : Ty) (e : JE) : P (String × Nat) := do
    match e with
    | .num n _ => return (if !as64 && t == .char then runeLit n else toString n, 7)
    | _ => let x ← expr c t e; return if as64 && t != .u 64 then (s!"uint64({x.1})", 7) else x
  if isLit a && isLit b then return (bin o s!"uint64({lit a})" (toString (lit b)), 3)
  let t ← tyOf c (if isLit a then b else a)
  let same : Bool ← if isLit a then pure (lit a < max t) else if isLit b then pure (lit b < max t) else pure (t == (← tyOf c b))
  let ta := t
  let tb ← if isLit a || isLit b then pure t else tyOf c b
  return (bin o (gparen 4 (← side (!same) ta a)) (gparen 4 (← side (!same) tb b)), 3)

partial def op (c : Ctx) (t : Ty) (o : Op) (es : List JE) : P (String × Nat) := do
  let call (f : String) (t : Ty) (e : JE) : P (String × Nat) := return (s!"{f}({(← expr c t e).1})", 7)
  let post (f : String) (t : Ty) (e : JE) : P (String × Nat) := return (s!"{gparen 7 (← expr c t e)}.{f}()", 7)
  -- Go works constants out exactly, and refuses one that does not fit
  let wrap (w : Nat) (s : String) (p : Nat) (a b : JE) : P (String × Nat) := do
    let x ← expr c (.u w) a
    let x := if isConst a && isConst b then (s!"rt.Same({x.1})", 7) else x
    return (bin s (gparen p x) (gparen (p + 1) (← expr c (.u w) b)), p)
  match o, es with
  | .natAdd, [a, b] => method c "Add" .nat a b | .intAdd, [a, b] => method c "Add" .int a b
  | .natSub, [a, b] => method c "Sub" .nat a b | .intSub, [a, b] => method c "Sub" .int a b
  | .natMul, [a, b] => method c "Mul" .nat a b | .intMul, [a, b] => method c "Mul" .int a b
  | .natDiv, [a, b] => method c "Div" .nat a b | .intDiv, [a, b] => method c "Div" .int a b
  | .natMod, [a, b] => method c "Mod" .nat a b | .intMod, [a, b] => method c "Mod" .int a b
  | .natLt, [a, b] => method c "Lt" .nat a b | .intLt, [a, b] => method c "Lt" .int a b
  | .natLe, [a, b] => method c "Le" .nat a b | .intLe, [a, b] => method c "Le" .int a b
  | .natEq, [a, b] => infix' c "==" 3 .nat a b | .intEq, [a, b] => infix' c "==" 3 .int a b
  | .strEq, [a, b] => infix' c "==" 3 .str a b
  | .intOfNat, [a] => post "ToInt" .nat a
  | .intToNat, [a] => post "ToNat" .int a
  | .uOfNat w, [.big n _] => return (s!"uint{w}({n.toNat % 2 ^ w})", 7)
  -- the low bits of a machine number
  | .uOfNat w, [.prim .charToNat [a]] => call s!"uint{w}" .char a
  | .uOfNat w, [.prim (.uToNat v) [a]] => call s!"uint{w}" (.u v) a
  | .uOfNat w, [a] => do
    let x ← post "Low64" .nat a
    return if w == 64 then x else (s!"uint{w}({x.1})", 7)
  | .uToNat 64, [a] => call "rt.NatOf" (.u 64) a
  | .uToNat w, [a] => return (s!"rt.NatOf(uint64({(← expr c (.u w) a).1}))", 7)
  | .charToNat, [a] => return (s!"rt.NatOf(uint64({(← expr c .char a).1}))", 7)
  | .uAdd w, [a, b] => wrap w "+" 4 a b
  | .uSub w, [a, b] => wrap w "-" 4 a b
  | .uMul w, [a, b] => wrap w "*" 5 a b
  | .uXor w, [a, b] => wrap w "^" 4 a b
  | .uShr w, [a, b] => do
    let x ← expr c (.u w) a
    let y ← match b with
      | .prim (.uOfNat _) [.big n _] => pure (toString (n.toNat % 2 ^ w % w))
      | _ => pure (gparen 6 (bin "&" (gparen 5 (← expr c (.u w) b)) (toString (w - 1)), 5))
    return (bin ">>" (gparen 5 (if isConst a then (s!"rt.Same({x.1})", 7) else x)) y, 5)
  | .strLt, [a, b] => func c "rt.StrLt" [(.str, a), (.str, b)] []
  | .strAppend, [a, b] => infix' c "+" 4 .str a b
  | .strChars, [a] => call "rt.StrChars" .str a
  | .strOfChars, [a] => do call "rt.StrOfChars" (← listL c .char) a
  | .natRepr, [a] => post "String" .nat a
  | .charOfNat, [a] => call "rt.CharOfNat" .nat a
  | .arrEmpty t, [] => return (s!"[]{← c.go t}\{}", 7)
  | .arrSize, [a] => do call "rt.Len" (← tyOf c a) a
  | .arrGet, [a, i] => do
    let i ← match i with
      | .big n _ => pure (toString n)
      | i => pure (← post "Int" .nat i).1
    return (s!"{gparen 7 (← expr c (← tyOf c a) a)}[{i}]", 7)
  | .arrSet, [a, i, x] => do let e ← arrOf t; func c "rt.SetAt" [(t, a), (.nat, i), (e, x)] [e]
  | .arrPush, [a, x] => do let e ← arrOf t; func c "rt.Push" [(t, a), (e, x)] [e]
  | .listRevAppend, [a, b] => do
    let f := if ← isChars c t then "rt.ReverseChars" else "rt.Reverse"
    if b matches .null then func c f [(t, a)] [] else func c (f ++ "Onto") [(t, a), (t, b)] []
  | .arrAppend, [a, b] => func c "rt.Append" [(t, a), (t, b)] []
  | .arrSlice, [a, i, j] => func c "rt.Slice" [(t, a), (.nat, i), (.nat, j)] []
  | .arrOfList, [a] => do let e ← arrOf t; if e == .char then func c "rt.SliceOfChars" [(← listL c e, a)] [] else func c "rt.OfList" [(← listL c e, a)] [e]
  | .arrToList, [a] => do let e ← c.elem (← labelOf t); if e == .char then func c "rt.CharsOf" [(.arr e, a)] [] (more := "...") else func c "rt.ToList" [(.arr e, a)] [e]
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

def lines (s : String) : List String := s.splitOn "\n"
def inner (b : List String) : List String := b.map ("\t" ++ ·)

/-- The names that some lines declare, not inside anything. -/
def declared (ls : List String) : List String := ls.flatMap fun l =>
  if l.startsWith "\t" then [] else
  if l.startsWith "var " then ((l.splitOn " ")[1]?).toList
  else match l.splitOn " := " with | x :: _ :: _ => if (x.splitOn " ").length == 1 then [x] else [] | _ => []
/-- Some lines, then others: a block only if both declare some name. -/
def sequence (a b : List String) : List String :=
  if (declared a).any (declared b).contains then ["{"] ++ inner a ++ ["}"] ++ b else a ++ b
/-- The lines `} else { b }`; when `b` is one `if`, `} else if …`. -/
def elseLines (b : List String) : List String :=
  let top := b.filter fun l => !l.startsWith "\t"
  match b with
  | h :: r => if h.startsWith "if " && top.getLast? == some "}" && (top.drop 1).all (fun l => l == "}" || l.startsWith "} else") && top.count "}" == 1
    then ("} else " ++ h) :: r else ["} else {"] ++ inner b ++ ["}"]
  | [] => ["}"]

mutual
/-- The lines of some statements, of a function that returns `r`. `last`: they end the loop's body, where
`continue` says nothing. -/
partial def stmts (c : Ctx) (r : Ty) (last : Bool) (b : List JS) : P (List String) := do
  let outer ← get
  modify ({ · with before := [] })
  let ls ← stmts' c r last b
  let mine := (← get).before
  -- (a name that these statements give a copy is free again after them)
  modify ({ · with before := outer.before, temps := outer.temps })
  return mine ++ ls
partial def stmts' (c : Ctx) (r : Ty) (last : Bool) : List JS → P (List String)
  | [] => return []
  | .const x t e :: rest => do
    let s := (← expr c t e).1
    let y ← c.name x
    -- two branches may use a name for values of two types
    let (ls, used) ← tracked x (stmts { c with tys := (x, t) :: c.tys } r last rest)
    if !used then return lines s!"_ = {s}" ++ ls
    let typed ← c.vague t e
    let ty ← c.go t
    return lines (if typed then s!"var {y} {ty} = {s}" else s!"{y} := {s}") ++ ls
  | .decl x t :: .block b :: rest => do
    let y ← c.name x
    let c := { c with tys := (x, t) :: c.tys }
    -- nothing follows the block that could be taken for what it declares
    let b ← stmts c r false b
    let (ls, used) ← tracked x (stmts c r last rest)
    return s!"var {y} {← c.go t}" :: sequence b ((if used then [] else [s!"_ = {y}"]) ++ ls)
  | .decl .. :: _ => throw "a variable without its block"
  | .set x e :: rest => do
    let some t := c.tys.lookup x | throw x
    let s := (← expr c t e).1
    -- `a = a` (go vet says so) is nothing: a list taken apart and put together again
    if s == (← c.name x) then return ← stmts c r last rest
    return lines s!"{← c.name x} = {s}" ++ (← stmts (c.forget x) r last rest)
  | .ret e :: _ => return lines s!"return {(← expr c r e).1}"
  | .cont :: _ => return if last then [] else ["continue"]
  | .block b :: rest => do
    let ls ← stmts c r false b
    return sequence ls (← stmts c r last rest)
  | .ifS q a [] :: rest => do
    let (head, a) ← ifThen c r q a
    let more ← if TypeScript.leaves a.1 then assuming c r last [(false, q)] rest else stmts c r last rest
    return [head] ++ inner a.2 ++ ["}"] ++ more
  | .ifS q a b :: rest => do
    let (head, a) ← ifThen c r q a
    let b ← assuming c r false [(false, q)] b
    return [head] ++ inner a.2 ++ elseLines b ++ (← stmts c r last rest)
  | .switch k cs d :: rest => do
    let (tagOf, kt) ← match k with
      | .mem e "tag" => do let t ← tyOf c e; pure (some e, t)
      | k => do let t ← tyOf c k; pure (none, t)
    let .data l := kt | throw "switch"
    let dt ← c.data l
    let binder ← tagOf.mapM c.nameFor
    let eq (n : String) : JE := .eqs k n
    let dl ← assuming { c with taken := binder.toList ++ c.taken } r false (cs.map fun (n, _) => (false, eq n)) d
    -- each case, its text, and whether it uses the value as its own constructor's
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
      let (head, _, ls) ← ifThen c r (eq n) b
      if TypeScript.leaves b && rest.isEmpty then return [head] ++ inner ls ++ ["}"] ++ dl
      return [head] ++ inner ls ++ elseLines dl ++ more
    | _ =>
      let groups := arms.foldl (init := ([] : List (List String × List String × Bool))) fun gs (n, _, ls, used) =>
        if !used && gs.any (fun g => !g.2.2 && g.2.1 == ls) then gs.map fun g => if !g.2.2 && g.2.1 == ls then (g.1 ++ [n], g.2) else g
        else gs ++ [([n], ls, used)]
      let label (n : String) : String := if tagOf.isSome then dt.ctor n else dt.base ++ exported n
      let head ← match tagOf, binder with
        | some e, some y => do
          let s := gparen 7 (← expr c kt e)
          pure (if arms.any (·.2.2.2) then s!"switch {y} := {s}.(type) \{" else s!"switch {s}.(type) \{")
        | _, _ => pure s!"switch {(← expr c kt k).1} \{"
      return [head] ++ (groups.flatMap fun (ns, ls, _) => [s!"case {", ".intercalate (ns.map label)}:"] ++ inner ls) ++
        ["default:"] ++ inner dl ++ ["}"] ++ more

/-- `if q {` and the lines of `a`; a value whose constructor `q` tests is named as that constructor's. -/
partial def ifThen (c : Ctx) (r : Ty) (q : JE) (a : List JS) : P (String × List JS × List String) := do
  if let .eqs (.mem e "tag") n := q then
    let .data l ← tyOf c e | throw "tag"
    let d ← c.data l
    if (c.known d e).isNone then
      let y ← c.nameFor e
      let some p := pathKey e | throw "tag"
      let s := gparen 7 (← expr c (.data l) e)
      let (ls, used) ← tracked y (stmts { c with facts := ⟨p, n, some y⟩ :: c.facts, taken := y :: c.taken } r false a)
      return (s!"if {if used then y else "_"}, ok := {s}.({d.ctor n}); ok \{", a, ls)
  let s := (← expr c boolTy q).1
  return (s!"if {s} \{", a, ← assuming c r false [(true, q)] a)

/-- The lines of `b` where each of `qs` is what it says: values whose constructors that settles get a name first. -/
partial def assuming (c : Ctx) (r : Ty) (last : Bool) (qs : List (Bool × JE)) (b : List JS) : P (List String) := do
  let c' := qs.foldl (fun c (v, q) => c.learn v q) c
  let paths := (qs.flatMap fun (v, q) => let s := says v q; s.1 ++ s.2).map (·.1)
  let rec go (c' : Ctx) (seen : List String) : List JE → P (List String)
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
      return [s!"{y} := {gparen 7 (← expr c (.data l) e)}.({d.ctor k.ctor})"] ++ ls
  go c' [] paths
end

/-! ## Types -/

/-- A type of a user's: its Go name and its type arguments' text. -/
partial def goType (t : Expr) (mirrors : List Name := []) : MetaM String := do
  let t ← whnfR (noId t)
  if t.isForall then
    return ← forallTelescope t fun xs b => do
      return s!"func({", ".intercalate (← xs.toList.mapM fun x => do goType (← inferType x) mirrors)}) {← goType b mirrors}"
  let args := t.getAppArgs
  match t.getAppFn.constName? with
  | some ``Nat => return "rt.Nat" | some ``Int => return "rt.Int"
  | some ``UInt64 => return "uint64" | some ``UInt32 => return "uint32"
  | some ``UInt16 => return "uint16" | some ``UInt8 => return "uint8"
  | some ``Char => return "rune" | some ``String => return "string" | some ``Bool => return "bool"
  | some ``List => if (← whnfR args[0]!).isConstOf ``Char then return "rt.Chars" else return s!"*rt.List[{← goType args[0]! mirrors}]"
  | some ``Array => return s!"[]{← goType args[0]! mirrors}"
  | some ``Option => return s!"*{← goType args[0]! mirrors}"
  | some ``Prod => return s!"rt.Pair[{← goType args[0]! mirrors}, {← goType args[1]! mirrors}]"
  | some ``Map => return s!"*rt.Map[{← goType args[0]! mirrors}, {← goType args[1]! mirrors}]"
  | some ``Set => return s!"rt.Set[{← goType args[0]! mirrors}]"
  | some c => return exported c.getString! ++ (if mirrors.contains c then "Core" else "") ++ (← targs t mirrors)
  | none =>
    if t.isFVar then return TypeScript.tyVar (← t.fvarId!.getUserName)
    throwError "no Go type for{indentExpr t}"
where
  targs (t : Expr) (mirrors : List Name := []) : MetaM String := do
    let args ← typeArgs t
    if args.isEmpty then return "" else return s!"[{", ".intercalate (← args.mapM fun a => goType a mirrors)}]"

/-- As `Leanto.Backend.TypeScript.cfgOf`; every option is `nil` or a pointer, and Go has neither `c ? a : b` nor a copy with changes. -/
def cfgOf (st : St) (wrapped : List String := []) : Cfg where
  D := st.types.toList.map fun t => (t.label, ⟨if t.lean.isAppOf ``Option then .nul else TypeScript.shapeOf t, t.ctors⟩)
  S := st.fns.toList.map fun f => ((if wrapped.contains f.name then f.name ++ "Core" else f.name), f.sig)
  forms := false

def dataOf (t : TyInfo) (s : Shape) (mirrors : List Name := []) : MetaM Data := do
  let e ← whnfR (noId t.lean)
  let args ← goType.targs e mirrors
  let base := match e.getAppFn.constName? with
    | some ``List => "rt.List" | some ``Map => "rt.Map" | some ``Set => "rt.Set" | some ``Prod => "rt.Pair"
    | some c => exported c.getString! ++ (if mirrors.contains c then "Core" else "") | none => "?"
  let ofChars ← if e.isAppOf ``List then (do pure ((← whnfR e.appArg!).isConstOf ``Char)) else pure false
  let kind : Kind := if ofChars then .chars else if e.isAppOf ``List then .list else if e.isAppOf ``Option then .opt else if e.isAppOf ``Map then .map
    else if e.isAppOf ``Set then .set else if e.isAppOf ``Prod then .pair else .user
  if kind == .opt then return { kind, shape := s, base := ← goType e.getAppArgs[0]! mirrors, args := "", ctors := t.ctors }
  return { kind, shape := s, base, args, ctors := t.ctors }

def distinct (what : String) (xs : List String) : MetaM Unit := do
  for x in xs do if xs.count x > 1 then throwError "{what}: two things are called {x} in the generated code"

partial def goHostType (t : Expr) (mirrors : List Name) : MetaM String := do
  let t ← whnfR (noId t)
  if t.isForall then
    return ← forallTelescope t fun xs b => do
      return s!"func({", ".intercalate (← xs.toList.mapM fun x => do goHostType (← inferType x) mirrors)}) {← goHostType b mirrors}"
  let args := t.getAppArgs
  match t.getAppFn.constName? with
  | some ``Nat => return "rt.Nat" | some ``Int => return "rt.Int"
  | some ``UInt64 => return "uint64" | some ``UInt32 => return "uint32"
  | some ``UInt16 => return "uint16" | some ``UInt8 => return "uint8"
  | some ``Char => return "rune" | some ``String => return "string" | some ``Bool => return "bool"
  | some ``List => if (← whnfR args[0]!).isConstOf ``Char then return "rt.Chars" else return s!"[]{← goHostType args[0]! mirrors}"
  | some ``Array => return s!"[]{← goHostType args[0]! mirrors}"
  | some ``Option => return s!"*{← goHostType args[0]! mirrors}"
  | some ``Prod => return s!"rt.Pair[{← goHostType args[0]! mirrors}, {← goHostType args[1]! mirrors}]"
  | some ``Map | some ``Set => goType t mirrors
  | some c =>
    let targs ← typeArgs t
    let nm := exported c.getString!
    if targs.isEmpty then return nm
    return s!"{nm}[{", ".intercalate (← targs.mapM fun a => goHostType a mirrors)}]"
  | none =>
    if t.isFVar then return TypeScript.tyVar (← t.fvarId!.getUserName)
    return ← goType t mirrors

/-- The Go declarations of a user's type, and the names they declare. -/
def declType (st : St) (c : Name) (mirrors : List Name := []) (host : Bool := false) : MetaM (String × List String) := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  let some ti := st.types.find? (·.lean.isAppOf c) | return ("", [])
  let params ← forallBoundedTelescope iv.type iv.numParams fun xs _ => do
    (← xs.toList.filterM fun x => return (← inferType x).isSort).mapM fun x => return TypeScript.tyVar (← x.fvarId!.getUserName)
  let ps := ", ".intercalate params
  let n := exported c.getString! ++ (if host then "" else if mirrors.contains c then "Core" else "")
  let decl := if params.isEmpty then "" else s!"[{ps} any]"
  let here := if params.isEmpty then "" else s!"[{ps}]"
  let ctors ← iv.ctors.zip ti.ctors |>.mapM fun (cn, (name, fs)) => do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let ts ← (← Leanto.Frontend.dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do if host then goHostType (← inferType y) mirrors else goType (← inferType y) mirrors
      distinct s!"{n}.{name}" (fs.map (exported ·.1))
      return (exported name, (align ((fs.zip ts).map fun ((f, _), t) => (exported f, t))).map (s!"\t{·}\n"))
  let struct (n decl : String) (fs : List String) : String :=
    if fs.isEmpty then s!"type {n}{decl} struct\{}\n" else s!"type {n}{decl} struct \{\n{String.join fs}}\n"
  match TypeScript.shapeOf ti with
  | .enum =>
    let cs := ctors.map fun (c, _) => n ++ c
    let first := cs.head!
    return (s!"type {n} uint8\n\nconst (\n\t{first} {n} = iota\n{String.join (cs.tail.map (s!"\t{·}\n"))})\n", n :: cs)
  | .struct => return (struct n decl ctors.head!.2, [n])
  | _ =>
    let head := s!"// {n} is one of {", ".intercalate (ctors.map (n ++ ·.1))}.\ntype {n}{decl} interface\{ is{n}({ps}) }\n"
    return (head ++ String.join (ctors.map fun (c, fs) => "\n" ++ struct (n ++ c) decl fs) ++ "\n" ++
      String.join ((align (ctors.map fun (c, _) => (s!"func ({n ++ c}{here}) is{n}({ps})", "{}"))).map (· ++ "\n")), n :: ctors.map (n ++ ·.1))


/-! ## Host-shaped boundaries (see TSPrint's boundary section) -/

partial def mentionsListGo (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : Bool :=
  let rec go (seen : List String) (t : Ty) : Bool :=
    match t with
    | .arr α => go seen α
    | .data l =>
      if TypeScript.headOfB l == "List" then
        match TypeScript.elemTyB st all l 0 with
        | .char => false
        | α => true || go seen α
      else if mirrors.contains l then true
      else
        let ftys := ((TypeScript.tyInfoOfB st l).map fun ti => ti.ctors.flatMap fun (_, fs) => fs.map (·.2)).getD []
        ftys.any fun ft => !(seen.contains l) && go (l :: seen) ft
    | _ => false
  go [] t

def needsConvGo (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : Bool :=
  mentionsListGo st all mirrors t

def shortGoB (l : String) : String := exported (TypeScript.headOfB l)

partial def coreTyStrGo (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : String :=
  match t with
  | .fn .. =>
    let (as, r) := t.uncurry
    s!"func({", ".intercalate (as.map (coreTyStrGo st all mirrors))}) {coreTyStrGo st all mirrors r}"
  | .nat => "rt.Nat"
  | .int => "rt.Int"
  | .u 64 => "uint64"
  | .u 32 => "uint32"
  | .u 16 => "uint16"
  | .u 8 => "uint8"
  | .u w => s!"uint{w}"
  | .char => "rune"
  | .str => "string"
  | .arr α => s!"[]{coreTyStrGo st all mirrors α}"
  | .data l =>
    if TypeScript.headOfB l == "List" then
      match TypeScript.elemTyB st all l 0 with
      | .char => "rt.Chars"
      | α => s!"*rt.List[{coreTyStrGo st all mirrors α}]"
    else if TypeScript.headOfB l == "Option" then s!"*{coreTyStrGo st all mirrors (TypeScript.elemTyB st all l 0)}"
    else if TypeScript.headOfB l == "Pair" then
      s!"rt.Pair[{coreTyStrGo st all mirrors (TypeScript.elemTyB st all l 0)}, {coreTyStrGo st all mirrors (TypeScript.elemTyB st all l 1)}]"
    else if TypeScript.headOfB l == "Map" then
      s!"*rt.Map[{coreTyStrGo st all mirrors (TypeScript.elemTyB st all l 0)}, {coreTyStrGo st all mirrors (TypeScript.elemTyB st all l 1)}]"
    else if TypeScript.headOfB l == "Set" then s!"rt.Set[{coreTyStrGo st all mirrors (TypeScript.elemTyB st all l 0)}]"
    else if TypeScript.headOfB l == "Bool" then "bool"
    else
      let nm := shortGoB l ++ (if mirrors.contains l || mirrors.contains ((l.splitOn "<").headD l) then "Core" else "")
      match TypeScript.labelArgsB l with
      | [] => nm
      | args => s!"{nm}[{", ".intercalate (args.map fun k => ((all.find? (·.key == k)).map (coreTyStrGo st all mirrors)).getD "any")}]"

partial def hostTyStrGo (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : String :=
  match t with
  | .arr α => s!"[]{hostTyStrGo st all mirrors α}"
  | .data l =>
    if TypeScript.headOfB l == "List" then
      match TypeScript.elemTyB st all l 0 with
      | .char => "rt.Chars"
      | α => s!"[]{hostTyStrGo st all mirrors α}"
    else if TypeScript.headOfB l == "Option" then s!"*{hostTyStrGo st all mirrors (TypeScript.elemTyB st all l 0)}"
    else if TypeScript.headOfB l == "Pair" then
      s!"rt.Pair[{hostTyStrGo st all mirrors (TypeScript.elemTyB st all l 0)}, {hostTyStrGo st all mirrors (TypeScript.elemTyB st all l 1)}]"
    else
      match TypeScript.labelArgsB l with
      | [] => if mirrors.contains l then shortGoB l else coreTyStrGo st all mirrors t
      | args => s!"{shortGoB l}[{", ".intercalate (args.zipIdx.map fun (_, i) => hostTyStrGo st all mirrors (TypeScript.elemTyB st all l i))}]"
  | _ => coreTyStrGo st all mirrors t

/-- A Go function from `p` to `r` whose body is `e` (of `a`): the function
itself when `e` only calls one, so that fewer closures hold others, and
written as gofmt writes it. -/
def goFn (p r e : String) : String :=
  let f := e.dropEnd 3 |>.toString
  if e.endsWith "(a)" && !f.isEmpty && !f.startsWith "rt." && f.all (fun c => c.isAlphanum || c == '_' || c == '.') then f
  -- gofmt keeps a function on one line only when it is short: header and body within 100
  else if s!"func(a {p}) {r}".length + s!"return {e}".length ≤ 100 && !e.contains '\n' then s!"func(a {p}) {r} \{ return {e} }"
  -- (written where a statement of a function's body is: one tab in)
  else s!"func(a {p}) {r} \{\n\t\treturn {e.replace "\n" "\n\t"}\n\t}"

partial def toCoreEGo (st : St) (all : List Ty) (mirrors : List String) (t : Ty) (v : String) : String :=
  match t with
  | .arr α => if needsConvGo st all mirrors α then s!"rt.MapSlice({v}, {goFn (hostTyStrGo st all mirrors α) (coreTyStrGo st all mirrors α) (toCoreEGo st all mirrors α "a")})" else v
  | .data l =>
    if TypeScript.headOfB l == "List" then
      match TypeScript.elemTyB st all l 0 with
      | .char => v
      | α => if needsConvGo st all mirrors α then s!"rt.ListMap({v}, {goFn (hostTyStrGo st all mirrors α) (coreTyStrGo st all mirrors α) (toCoreEGo st all mirrors α "a")})" else s!"rt.ToList({v})"
    else if TypeScript.headOfB l == "Pair" then
      s!"rt.PairOf({toCoreEGo st all mirrors (TypeScript.elemTyB st all l 0) (v ++ ".A")}, {toCoreEGo st all mirrors (TypeScript.elemTyB st all l 1) (v ++ ".B")})"
    else if TypeScript.headOfB l == "Option" || TypeScript.headOfB l == "Except" then
      if needsConvGo st all mirrors t then s!"toCore{TypeScript.convKeyB t}({v})" else v
    else if mirrors.contains l then s!"{uncap (shortGoB l)}FromHost({v})"
    else if needsConvGo st all mirrors t then
      match TypeScript.tyInfoOfB st l with
      | some ti => if TypeScript.shapeOf ti matches .struct | .union then s!"toCore{TypeScript.convKeyB t}({v})" else v
      | none => v
    else v
  | _ => v

partial def toHostEGo (st : St) (all : List Ty) (mirrors : List String) (t : Ty) (v : String) : String :=
  match t with
  | .arr α => if needsConvGo st all mirrors α then s!"rt.MapSlice({v}, {goFn (coreTyStrGo st all mirrors α) (hostTyStrGo st all mirrors α) (toHostEGo st all mirrors α "a")})" else v
  | .data l =>
    if TypeScript.headOfB l == "List" then
      match TypeScript.elemTyB st all l 0 with
      | .char => v
      | α => if needsConvGo st all mirrors α then s!"rt.OfListMap({v}, {goFn (coreTyStrGo st all mirrors α) (hostTyStrGo st all mirrors α) (toHostEGo st all mirrors α "a")})" else s!"rt.OfList({v})"
    else if TypeScript.headOfB l == "Pair" then
      s!"rt.PairOf({toHostEGo st all mirrors (TypeScript.elemTyB st all l 0) (v ++ ".A")}, {toHostEGo st all mirrors (TypeScript.elemTyB st all l 1) (v ++ ".B")})"
    else if TypeScript.headOfB l == "Option" || TypeScript.headOfB l == "Except" then
      if needsConvGo st all mirrors t then s!"toHost{TypeScript.convKeyB t}({v})" else v
    else if mirrors.contains l then s!"{uncap (shortGoB l)}ToHost({v})"
    else if needsConvGo st all mirrors t then
      match TypeScript.tyInfoOfB st l with
      | some ti => if TypeScript.shapeOf ti matches .struct | .union then s!"toHost{TypeScript.convKeyB t}({v})" else v
      | none => v
    else v
  | _ => v

def convOneGo (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : List String :=
  let k := TypeScript.convKeyB t
  match t with
  | .data l =>
    if TypeScript.headOfB l == "Option" then
      let α := TypeScript.elemTyB st all l 0
      let some_ := if TypeScript.nullableTyB α then "rt.Some(x)" else "&x"
      [s!"func toCore{k}(v {hostTyStrGo st all mirrors t}) {coreTyStrGo st all mirrors t} \{",
        "\tif v == nil {",
        "\t\treturn nil",
        "\t}",
        s!"\tx := {toCoreEGo st all mirrors α "(*v)"}",
        s!"\treturn {some_}",
        "}", "",
        s!"func toHost{k}(v {coreTyStrGo st all mirrors t}) {hostTyStrGo st all mirrors t} \{",
        "\tif v == nil {",
        "\t\treturn nil",
        "\t}",
        s!"\tx := {toHostEGo st all mirrors α "(*v)"}",
        "\treturn &x",
        "}", ""]
    else if TypeScript.headOfB l == "Except" then
      let eh := hostTyStrGo st all mirrors (TypeScript.elemTyB st all l 0)
      let ec := coreTyStrGo st all mirrors (TypeScript.elemTyB st all l 0)
      let ah := hostTyStrGo st all mirrors (TypeScript.elemTyB st all l 1)
      let ac := coreTyStrGo st all mirrors (TypeScript.elemTyB st all l 1)
      [s!"func toCore{k}(v Except[{eh}, {ah}]) Except[{ec}, {ac}] \{",
        s!"\tif ok, isOk := v.(ExceptOk[{eh}, {ah}]); isOk \{",
        s!"\t\treturn ExceptOk[{ec}, {ac}]\{A: {toCoreEGo st all mirrors (TypeScript.elemTyB st all l 1) "ok.A"}}",
        "\t}",
        s!"\terr := v.(ExceptError[{eh}, {ah}])",
        s!"\treturn ExceptError[{ec}, {ac}]\{A: err.A}",
        "}", "",
        s!"func toHost{k}(v Except[{ec}, {ac}]) Except[{eh}, {ah}] \{",
        s!"\tif ok, isOk := v.(ExceptOk[{ec}, {ac}]); isOk \{",
        s!"\t\treturn ExceptOk[{eh}, {ah}]\{A: {toHostEGo st all mirrors (TypeScript.elemTyB st all l 1) "ok.A"}}",
        "\t}",
        s!"\terr := v.(ExceptError[{ec}, {ac}])",
        s!"\treturn ExceptError[{eh}, {ah}]\{A: err.A}",
        "}", ""]
    else
      match TypeScript.tyInfoOfB st l with
      | some ti =>
        if !(mirrors.contains l) && (TypeScript.shapeOf ti matches .struct | .union) then
          match TypeScript.shapeOf ti with
          | .struct =>
            let fs := ti.ctors.head!.2
            let fh := ", ".intercalate (fs.map fun (f, ft) => s!"{exported f}: {toCoreEGo st all mirrors ft (s!"v.{exported f}")}")
            let fc := ", ".intercalate (fs.map fun (f, ft) => s!"{exported f}: {toHostEGo st all mirrors ft (s!"v.{exported f}")}")
            [s!"func toCore{k}(v {hostTyStrGo st all mirrors t}) {coreTyStrGo st all mirrors t} \{",
              s!"\treturn {coreTyStrGo st all mirrors t}\{{fh}}",
              "}", "",
              s!"func toHost{k}(v {coreTyStrGo st all mirrors t}) {hostTyStrGo st all mirrors t} \{",
              s!"\treturn {hostTyStrGo st all mirrors t}\{{fc}}",
              "}", ""]
          | .union =>
            let hArgs := (TypeScript.labelArgsB l).zipIdx.map fun (_, i) => hostTyStrGo st all mirrors (TypeScript.elemTyB st all l i)
            let cArgs := (TypeScript.labelArgsB l).zipIdx.map fun (_, i) => coreTyStrGo st all mirrors (TypeScript.elemTyB st all l i)
            let hInst := if hArgs.isEmpty then "" else s!"[{", ".intercalate hArgs}]"
            let cInst := if cArgs.isEmpty then "" else s!"[{", ".intercalate cArgs}]"
            let coreShort := shortGoB l ++ (if mirrors.contains ((l.splitOn "<").headD l) then "Core" else "")
            let fh := ti.ctors.flatMap fun (cn, fs) =>
              [s!"\tcase {shortGoB l}{exported cn}{hInst}:",
                s!"\t\treturn {coreShort}{exported cn}{cInst}\{{", ".intercalate (fs.map fun (f, ft) => s!"{exported f}: {toCoreEGo st all mirrors ft (s!"v.{exported f}")}")}}"]
            let fc := ti.ctors.flatMap fun (cn, fs) =>
              [s!"\tcase {coreShort}{exported cn}{cInst}:",
                s!"\t\treturn {shortGoB l}{exported cn}{hInst}\{{", ".intercalate (fs.map fun (f, ft) => s!"{exported f}: {toHostEGo st all mirrors ft (s!"v.{exported f}")}")}}"]
            [s!"func toCore{k}(v {hostTyStrGo st all mirrors t}) {coreTyStrGo st all mirrors t} \{",
              "\tswitch v := v.(type) {"] ++ fh ++
              ["\t}", "\treturn nil", "}", "",
               s!"func toHost{k}(v {coreTyStrGo st all mirrors t}) {hostTyStrGo st all mirrors t} \{",
               "\tswitch v := v.(type) {"] ++ fc ++
              ["\t}", "\treturn nil", "}", ""]
          | _ =>
            [s!"func toCore{k}(v {hostTyStrGo st all mirrors t}) {coreTyStrGo st all mirrors t} \{",
              s!"\treturn {toCoreEGo st all mirrors t "v"}",
              "}", "",
              s!"func toHost{k}(v {coreTyStrGo st all mirrors t}) {hostTyStrGo st all mirrors t} \{",
              s!"\treturn {toHostEGo st all mirrors t "v"}",
              "}", ""]
        else
          [s!"func toCore{k}(v {hostTyStrGo st all mirrors t}) {coreTyStrGo st all mirrors t} \{",
            s!"\treturn {toCoreEGo st all mirrors t "v"}",
            "}", "",
            s!"func toHost{k}(v {coreTyStrGo st all mirrors t}) {hostTyStrGo st all mirrors t} \{",
            s!"\treturn {toHostEGo st all mirrors t "v"}",
            "}", ""]
      | none =>
        [s!"func toCore{k}(v {hostTyStrGo st all mirrors t}) {coreTyStrGo st all mirrors t} \{",
          s!"\treturn {toCoreEGo st all mirrors t "v"}",
          "}", "",
          s!"func toHost{k}(v {coreTyStrGo st all mirrors t}) {hostTyStrGo st all mirrors t} \{",
          s!"\treturn {toHostEGo st all mirrors t "v"}",
          "}", ""]
  | _ =>
      [s!"func toCore{k}(v {hostTyStrGo st all mirrors t}) {coreTyStrGo st all mirrors t} \{",
        s!"\treturn {toCoreEGo st all mirrors t "v"}",
        "}", "",
        s!"func toHost{k}(v {coreTyStrGo st all mirrors t}) {hostTyStrGo st all mirrors t} \{",
        s!"\treturn {toHostEGo st all mirrors t "v"}",
        "}", ""]

def convDeclsGo (st : St) (all : List Ty) (mirrors : List String) (boundary : List Ty) : List String :=
  let needs := (TypeScript.walkTysB st boundary).filter fun t =>
    needsConvGo st all mirrors t &&
    !(match t with | .data l => mirrors.contains l | _ => false)
  (needs.foldl (fun (seen, out) t =>
    let k := TypeScript.convKeyB t
    if seen.contains k then (seen, out)
    else (k :: seen, out ++ convOneGo st all mirrors t)) ([], [])).2

def mirrorConvDeclGo (st : St) (all : List Ty) (mirrors : List String) (l : String) : List String :=
  match TypeScript.tyInfoOfB st l with
  | none => []
  | some ti =>
    let nm := shortGoB l
    let un := uncap nm
    match TypeScript.shapeOf ti with
    | .struct =>
      let fs := ti.ctors.head!.2
      let fh := ", ".intercalate (fs.map fun (f, ft) => s!"{exported f}: {toCoreEGo st all mirrors ft (s!"v.{exported f}")}")
      let fc := ", ".intercalate (fs.map fun (f, ft) => s!"{exported f}: {toHostEGo st all mirrors ft (s!"v.{exported f}")}")
      [s!"func {un}FromHost(v {nm}) {nm}Core \{",
        s!"\treturn {nm}Core\{{fh}}",
        "}", "",
        s!"func {un}ToHost(v {nm}Core) {nm} \{",
        s!"\treturn {nm}\{{fc}}",
        "}", ""]
    | .union =>
      let fh := ti.ctors.flatMap fun (cn, fs) =>
        [s!"\tcase {nm}{exported cn}:",
          s!"\t\treturn {nm}Core{exported cn}\{{", ".intercalate (fs.map fun (f, ft) => s!"{exported f}: {toCoreEGo st all mirrors ft (s!"v.{exported f}")}")}}"]
      let fc := ti.ctors.flatMap fun (cn, fs) =>
        [s!"\tcase {nm}Core{exported cn}:",
          s!"\t\treturn {nm}{exported cn}\{{", ".intercalate (fs.map fun (f, ft) => s!"{exported f}: {toHostEGo st all mirrors ft (s!"v.{exported f}")}")}}"]
      [s!"func {un}FromHost(v {nm}) {nm}Core \{",
        "\tswitch v := v.(type) {"] ++ fh ++
        ["\t}", "\treturn nil", "}", "",
         s!"func {un}ToHost(v {nm}Core) {nm} \{",
         "\tswitch v := v.(type) {"] ++ fc ++
        ["\t}", "\treturn nil", "}", ""]
    | _ => []

def mirrorConvDeclsGo (st : St) (all : List Ty) (mirrors : List String) : List String :=
  mirrors.flatMap (mirrorConvDeclGo st all mirrors)

partial def mirrorLabelsGo (st : St) (all : List Ty) (sigs : List Ty) : List String :=
  let reach := (TypeScript.walkTysB st sigs).filterMap fun t => match t with
    | .data l => if (TypeScript.headOfB l ∈ ["List", "Option", "Pair", "Map", "Set", "Bool"]) || (l.splitOn "<").length > 1 then none else some l
    | _ => none
  let rec fix (fuel : Nat) (mirrors : List String) : List String :=
    if fuel == 0 then mirrors
    else
      let add := reach.filter fun l =>
        if mirrors.contains l then false
        else
          let ftys := ((TypeScript.tyInfoOfB st l).map fun ti => ti.ctors.flatMap fun (_, fs) => fs.map (·.2)).getD []
          ftys.any (mentionsListGo st all mirrors)
      if add.isEmpty then mirrors else fix (fuel - 1) (mirrors ++ add)
  fix (reach.length + 1) []

/-- The module's text, and each exported function's public name. `Gen`'s schema uses the same list. `look` sees each function's text. -/
def moduleText (st : St) (roots : List Name) (package : String) (goModule : String := "leanto") (look : Check.Look := fun _ _ _ _ => pure ()) : MetaM (String × List (String × String × List String)) := do
  let isExpB (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
  let expSigTysB : List Ty := st.fns.toList.filter isExpB |>.flatMap fun f => f.sig.1 ++ [f.sig.2]
  let allTysB := TypeScript.walkTysB st expSigTysB
  let mirrorsB0 := mirrorLabelsGo st allTysB expSigTysB
  -- Except is not mirrored: its generic types hold host values as well as core ones
  let mirrorsB := mirrorsB0 ++ ((TypeScript.mirrorBaseConstsB st allTysB mirrorsB0 (TypeScript.untwinnedSigTys st isExpB)).filter (· != ``Except)).map (·.toString)
  let mirrorNamesB : List Name := mirrorsB.filterMap fun l =>
    ((TypeScript.tyInfoOfB st l).bind fun ti => ti.lean.getAppFn.constName?) <|>
    ((st.types.find? fun ti => ti.lean.getAppFn.constName?.map (·.toString) == some l).bind fun ti => ti.lean.getAppFn.constName?)
  -- a type with a host twin prints as `<Name>Core`, its twin under its name
  let mirrorNamesB := mirrorNamesB ++ (st.twinTypes ++ st.coreTypes).eraseDups.filter (!mirrorNamesB.contains ·)
  let convB : List String := (st.fns.toList.filter fun f =>
    isExpB f && (f.sig.1 ++ [f.sig.2]).any (needsConvGo st allTysB mirrorsB)).map (·.name)
  let prog : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let cfg := cfgOf st
  let some js := toJS cfg prog |
    let bad := prog.find? fun (f, ps, e) => (fnJS cfg 200 f ps e).isNone
    let badT := cfg.D.filter fun (_, d) => !okShape cfg.D d
    throwError "no Go for {bad.map (·.1)}; types {repr badT}"
  let mut types := #[]
  for f in st.fns do
    let (ts, r) ← lambdaTelescope f.lean fun xs b => return (← xs.mapM inferType, ← inferType b)
    for t in ts.push r do types ← TypeScript.userTypes t types
  -- and those that only a body mentions
  for t in st.types do types ← TypeScript.userTypes t.lean types
  types := types.filter (!st.omitTypes.contains ·)
  let comment (ls : List String) : String := String.join ((goDocLists ls).map fun l => if l.isEmpty then "//\n" else s!"// {l}\n")
  let ds ← types.toList.mapM fun c => do
    let (d, ns) ← declType st c mirrorNamesB
    if d.isEmpty then return (d, ns)
    let md ← if mirrorNamesB.contains c && !st.twinTypes.contains c then declType st c mirrorNamesB true else pure ("", [])
    return (comment (← TypeScript.docOf c) ++ d ++ (if md.1.isEmpty then "" else "\n" ++ md.1), ns ++ md.2)
  let typeNames := ds.flatMap (·.2)
  distinct "types" typeNames
  let data ← st.types.toList.zip cfg.D |>.mapM fun (t, (l, d)) => return (l, ← dataOf t d.shape mirrorNamesB)
  let isRoot (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
  -- what the host's arguments have to be asked about; a function with such an argument gets a wrapper that asks
  let hostSig (f : Fn) : List Ty := (((st.twins.lookup f.name).bind fun tw => st.fns.toList.find? (·.name == tw)).getD f).sig.1
  -- (without a twin the wrapper converts its arguments itself, and those aren't asked about: gen refuses such a function, tests print it)
  let askable (f : Fn) (t : Ty) : Bool := (st.twins.lookup f.name).isSome || !needsConvGo st allTysB mirrorsB t
  let known : Tree.W := ⟨.of (data.map fun (l, d) => (l, if d.kind == .opt then { d with base := "rt.Some" } else d)), exported, exported, .of [], .of []⟩
  let checked := Tree.toCheck known (TypeScript.walkTysB st ((st.fns.toList.filter fun f => isRoot f && !st.omitFns.contains f.name).flatMap fun f => (hostSig f).filter (askable f)))
  let wrappedB : List String := (st.fns.toList.filter fun f => convB.contains f.name ||
    isRoot f && (hostSig f).any fun t => askable f t && (Tree.ask (checked.map (·, "")) t Tree.vX).isSome).map (·.name)
  let mut fns : List (String × String) := []
  for f in st.fns do
    let n := if isRoot f && !wrappedB.contains f.name then exported f.name else if wrappedB.contains f.name then exported f.name ++ "Core" else uncap (camel f.name)
    -- (`v` and `i`: the variables of the functions that check the arguments)
    fns := fns ++ [(f.name, freeName (reserved ++ typeNames ++ fns.map (·.2) ++ (if checked.isEmpty then [] else ["v", "i"])) n)]
  let pubB := (st.fns.toList.filter fun f => wrappedB.contains f.name).foldl (fun acc f =>
    acc ++ [(f.name, freeName (reserved ++ typeNames ++ fns.map (·.2) ++ acc.map (·.2)) (exported f.name))]) []
  let checkers : Tree.Checkers := checked.foldl (init := []) fun (T : List (Ty × String)) t =>
    T ++ [(t, freeName (reserved ++ typeNames ++ fns.map (·.2) ++ pubB.map (·.2) ++ T.map (·.2) ++ ["v", "i"]) ("is" ++ TypeScript.checkedName t.key))]
  let convLinesB := convDeclsGo st allTysB mirrorsB (TypeScript.untwinnedSigTys st isExpB) ++ mirrorConvDeclsGo st allTysB (TypeScript.untwinnedMirrors st mirrorsB)
  let mut out := if convLinesB.isEmpty then "" else "\n" ++ "\n".intercalate convLinesB
  -- a twin whose function Go does not wrap (a list of characters is `rt.Chars` on both sides)
  let types' := ("Bool", ({ kind := .bool, shape := .bool, base := "bool", args := "", ctors := boolDef.ctors } : Data)) :: data
  let goText (t : Ty) : String := match (Ctx.go { types := types', sigs := cfg.S, fns } t).run {} with | .ok (s, _) => s | .error _ => "?"
  let ctorName (d : Data) (k : String) : String := d.base ++ exported k
  -- (an option's name is that of what it holds)
  let world : Check.World := { types := types'.map fun (l, d) => (l, if d.kind == .opt then { d with base := "rt.Some" } else d), sigs := cfg.S, fns, field := exported,
                               used := reserved ++ typeNames ++ fns.map (·.2) ++ checkers.map (·.2), checkers
                               wraps := st.fns.toList.filterMap fun f => do
                                 return (← pubB.lookup f.name, ← fns.lookup ((st.twins.lookup f.name).getD f.name), hostSig f) }
  let idle := st.twins.filterMap fun (o, tw) => if wrappedB.contains o then none else some tw
  for (f, (_, fn)) in (st.fns.toList.zip js).filter (fun (f, _) => !st.omitFns.contains f.name && !idle.contains f.name) do
    let some (ts, r) := cfg.S.lookup f.name | throwError f.name
    let sigH ← lambdaTelescope f.lean fun xs b => do
      let ps ← xs.toList.mapM fun x => do goHostType (← inferType x) mirrorNamesB
      return (ps, ← goHostType (← inferType b) mirrorNamesB)
    let tys := fn.params.zip ts ++ decls fn.body
    let mut locals : List (String × String) := []
    for (x, _) in tys do
      unless locals.any (·.1 == x) do
        locals := locals ++ [(x, freeName (reserved ++ typeNames ++ fns.map (·.2) ++ checkers.map (·.2) ++ locals.map (·.2)) x)]
    let c : Ctx := { types := ("Bool", { kind := .bool, shape := .bool, base := "bool", args := "", ctors := boolDef.ctors }) :: data, sigs := cfg.S, fns, tys, locals
                     taken := typeNames ++ fns.map (·.2) ++ checkers.map (·.2) ++ locals.map (·.2) }
    let text : P String := do
      let body ← stmts c r fn.loop fn.body
      let body := if fn.loop then ["for {"] ++ inner body ++ ["}"] else body
      let ps ← (fn.params.zip ts).mapM fun (p, t) => return s!"{← c.name p} {← c.go t}"
      return s!"func {(fns.lookup f.name).get!}({", ".intercalate ps}) {← c.go r} \{\n{"\n".intercalate (inner body)}\n}\n"
    match text.run {} with
    | .ok (t, _) =>
      look world f.name fn (spaced t)
      if !wrappedB.contains f.name then out := out ++ "\n" ++ comment (← TypeScript.fnDoc st roots f) ++ t
      if wrappedB.contains f.name then
        let toCoreName (ty : Ty) : String := match ty with
          | .data l => if mirrorsB.contains l then s!"{uncap (shortGoB l)}FromHost" else s!"toCore{TypeScript.convKeyB ty}"
          | _ => s!"toCore{TypeScript.convKeyB ty}"
        let toHostName (ty : Ty) : String := match ty with
          | .data l => if mirrorsB.contains l then s!"{uncap (shortGoB l)}ToHost" else s!"toHost{TypeScript.convKeyB ty}"
          | _ => s!"toHost{TypeScript.convKeyB ty}"
        let coreN := (fns.lookup f.name).get!
        let wargs := (fn.params.zip f.sig.1).map fun (p, ty) =>
          if needsConvGo st allTysB mirrorsB ty then s!"{toCoreName ty}({(locals.lookup p).getD p})" else (locals.lookup p).getD p
        let call := s!"{coreN}({", ".intercalate wargs})"
        let ret := if needsConvGo st allTysB mirrorsB f.sig.2 then s!"{toHostName f.sig.2}({call})" else call
        -- with a host twin (proved, over slices), the wrapper is a call of it
        let ret := match (st.twins.lookup f.name).bind (fun tw => fns.lookup tw) with
          | some tw => s!"{tw}({", ".intercalate (fn.params.map fun p => (locals.lookup p).getD p)})"
          | none => ret
        let pubN := (pubB.lookup f.name).getD coreN
        let psH := (fn.params.zip sigH.1).map fun (p, t) => s!"{(locals.lookup p).getD p} {t}"
        let body := Tree.guarded checkers (.ret (.id ret)) (fun p t => s!"{pubN}: {p}: expected {Tree.inWords known goText 4 t}")
          (fn.params.map (fun p => (locals.lookup p).getD p) |>.zip (hostSig f) |>.filter (askable f ·.2))
        out := out ++ "\n" ++ comment [if body.length > 1 then s!"{coreN} is {pubN}, without the checks of its arguments." else s!"{coreN} is {pubN}, on rt's lists."] ++ t
        out := out ++ "\n" ++ comment (← TypeScript.fnDoc st roots f) ++ s!"func {pubN}({", ".intercalate psH}) {sigH.2} \{\n{Tree.showBody body}}\n"
    | .error e => throwError "{f.name}: {e}"
  for (t, n) in checkers do
    let some b := Tree.checkBody known checkers t | throwError "leanto can't check that something is a {t.key}"
    out := out ++ "\n" ++ comment [s!"{n} tells whether v is {Tree.inWords known goText 4 t}."] ++ s!"func {n}(v {goText t}) bool \{\n{Tree.showBody b (((known.data t).map (·.args)).getD "")}}\n"
  out := String.join (ds.map ("\n" ++ ·.1)) ++ out
  let imp := if (out.splitOn "rt.").length > 1 then s!"\nimport \"{goModule}/rt\"\n" else ""
  let pub := (st.fns.toList.filter isRoot).map fun f => (f.name, ((pubB.lookup f.name) <|> (fns.lookup f.name)).get!, List.replicate f.sig.1.length "value")
  return (s!"// Code generated by leanto. DO NOT EDIT.\n\n// Package {package} is generated by leanto from Lean.\npackage {package}\n{imp}{spaced out}", pub)

open Elab Command in
/-- `#small_go "file.go" f g`: prove `f`, `g` and what they call, Lean to Go, and write the Go. -/
elab "#small_go " file:str ids:ident+ : command => liftTermElabM <| (withTheReader Core.Context ({ · with maxHeartbeats := 2000000 * 1000 }) : TermElabM Unit → TermElabM Unit) do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let st ← translateAll roots false
  let path : System.FilePath := file.getString
  let (text, _) ← moduleText st roots (path.fileStem.getD "generated")
  let base := roots.head! ++ `goModule
  proveAll base st false
  let thms ← TypeScript.proveLang ``goLang ``goOK `golang (cfgOf st) base st roots
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path text
  logInfo m!"proved from Lean to Go, {st.fns.size} functions: {thms}"

end Leanto.Backend.Go
