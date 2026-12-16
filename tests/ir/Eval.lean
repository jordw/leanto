import Leanto
import Leanto.Cli
import Leanto.IR.Eval
import Leanto.Backend.Rust
import Correctness.Target.Rust.Sem
import Leanto.Backend.GoCheck
import Leanto.Backend.Go
import Correctness.Target.Go.Sem
import Leanto.Backend.Java
import Leanto.Backend.JavaCheck
import Correctness.Target.Java.Sem
import Lean.Data.Json

/-!
# The Lean-computed vectors through the Core IR evaluator

`proposals/ir-eval.md`. Runs every replayed case (`Fixtures/Replay/*.lean`,
Lean's own results in `tests/vectors/replay.json`) and every named case
(`tests/vectors/cases.json`: `Fixtures.Cases.run which arg`, Lean's own
result) through the evaluator on the IR of the `Fixtures` environment,
lowered in-process (what `dump-ir` prints), and compares the result with
Lean's string. Several vector files may be given; a file's entries are
replayed cases when they carry `case`, named cases when they carry
`which`. `--arg-limit=N` skips the `deep.*`/`rec.*` named cases whose
plain-number argument exceeds `N` (at 20,000-1,000,000 deep they take
minutes interpreted, isort at 20,000 being quadratic; everything else in
both files takes seconds); lane `ir` passes `--arg-limit=1000`, except
under `bin/test --full` (slow.yml's nightly), which omits the flag and
runs the rest (about two minutes here).

For a case `f a b`:

* the suite gives the fixture module (`regress` is `Fixtures.Regress`, ...);
* the case text is read as a Lean expression (`Tm`): literals, operators,
  tuples, lists, arrays, anonymous constructors, `some`, `none`,
  `HashMap.ofList`, and calls of functions of that module. Each argument is
  elaborated at the type of the parameter it is given to (a numeral at
  `UInt8` is `UInt8.ofNat`, a numeral at `Float` is `Float.ofScientific`, ...);
* `f` is called in the evaluator and its result is encoded the way the
  `Enc` instances of `Fixtures/Replay.lean` encode it.

Outcomes: `agree`, `disagree` (a failure), `failed` (an evaluator fault the
IR must not produce: a failure), `refused` (a construct or primitive the
evaluator has no faithful meaning for: a failure, named in the report) and
`not read` (a case text the checker's reader does not elaborate: a failure,
named). The clean run has none of either, so any refusal or unread case
fails the lane: counting them as pass let an op with no evaluator arm
(e.g. lowering `Nat.min` to `.uint 8 "zzz"`: 273 refused) exit 0. A
primitive the fixture IR uses but the evaluator does not evaluate also
fails the run.

    bin/test --lang ir      (or: cd dev && lake exe leanto-ir-eval ../tests/vectors/replay.json ../tests/vectors/cases.json)
-/

open Lean (Json Name)
open Leanto Leanto.IR Leanto.IR.Eval

namespace IREval

/-! ## The reader: a case text as a Lean expression -/

inductive Tok where
  | num (s : String)
  | str (s : String)
  | chr (c : Char)
  | id (s : String)
  | sym (s : String)
  deriving BEq, Repr

/-- A term of the case texts. -/
inductive Tm where
  | num (s : String)
  | str (s : String)
  | chr (c : Char)
  | ident (s : String)
  | app (f : Tm) (args : List Tm)
  | neg (e : Tm)
  | bin (op : String) (a b : Tm)
  | tuple (es : List Tm)
  | list (es : List Tm)
  | array (es : List Tm)
  | anon (es : List Tm)
  | braces
  /-- `recv.name args`: a method of the receiver's type (`methodVal`). -/
  | method (recv : Tm) (name : String) (args : List Tm)
  /-- `(· .a.b)`: a function of its element, by a field path (`holePath`). -/
  | hole (path : List String)
  deriving Inhabited

/-- Lean's escapes in a string or character literal, from `cs` (after the
backslash); the decoded character and the rest. -/
partial def escapeOf : List Char → Except String (Char × List Char)
  | 'n' :: rest => .ok ('\n', rest)
  | 't' :: rest => .ok ('\t', rest)
  | 'r' :: rest => .ok ('\r', rest)
  | '\\' :: rest => .ok ('\\', rest)
  | '"' :: rest => .ok ('"', rest)
  | '\'' :: rest => .ok ('\'', rest)
  | 'x' :: rest =>
    -- decimal, greedy: the case texts write `escape c` = "\\x" ++ toString c.toNat
    let (ds, after) := rest.span Char.isDigit
    if ds.isEmpty then .error "bad \\x escape"
    else .ok (Char.ofNat (ds.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0), after)
  | 'u' :: '{' :: rest =>
    let (ds, rest') := rest.span (· != '}')
    match rest' with
    | '}' :: after => .ok (Char.ofNat ((ds.foldl (fun n c => n * 16 + (hexVal c).getD 0) 0)), after)
    | _ => .error "bad \\u escape"
  | 'u' :: a :: b :: c :: d :: rest =>
    match [a, b, c, d].mapM hexVal with
    | some ds => .ok (Char.ofNat (ds.foldl (fun n x => n * 16 + x) 0), rest)
    | none => .error "bad \\u escape"
  | c :: _ => .error s!"unknown escape \\{c}"
  | [] => .error "a backslash at the end"
where
  hexVal (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none

partial def lexStr (cs : List Char) (acc : String) : Except String (String × List Char) :=
  match cs with
  | '"' :: rest => .ok (acc, rest)
  | '\\' :: rest => do
    let (c, rest') ← escapeOf rest
    lexStr rest' (acc.push c)
  | c :: rest => lexStr rest (acc.push c)
  | [] => .error "an unterminated string"

/-- `s` without its first `n` characters. -/
def dropChars (n : Nat) (s : String) : String := String.ofList (s.toList.drop n)

def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '?' || c == '!' || c == '\''

/-- A `-` glued to a digit and not after a term (`intArith -1 0`, `(-1)`) is a
negative numeral, marked `~` for the lexer: the case texts write them so. -/
partial def markNegs : List Char → Option Char → List Char
  | '-' :: d :: rest, prev =>
    if d.isDigit && (prev.isNone || prev.any fun x => x.isWhitespace || "([,⟨".contains x)
    then '~' :: d :: markNegs rest (some d)
    else '-' :: markNegs (d :: rest) (some '-')
  | c :: rest, _ => c :: markNegs rest (some c)
  | [], _ => []

/-- The characters of a numeral (digits, `_`, a fraction, an exponent) and the rest. -/
def numChars (cs : List Char) : List Char × List Char :=
  let (ip, r1) := cs.span fun x => x.isDigit || x == '_'
  let (fp, r2) := match r1 with
    | '.' :: r => let (f, r') := r.span fun x => x.isDigit || x == '_'; ('.' :: f, r')
    | _ => ([], r1)
  let (ex, r3) := match r2 with
    | e :: r => if e == 'e' || e == 'E' then
        let (sg, r') := match r with
          | '-' :: q => (['-'], q)
          | '+' :: q => (['+'], q)
          | _ => ([], r)
        let (es, r'') := r'.span Char.isDigit
        (e :: (sg ++ es), r'')
      else ([], r2)
    | [] => ([], [])
  (ip ++ fp ++ ex, r3)

partial def lex (cs : List Char) : Except String (List Tok) :=
  match cs with
  | [] => .ok []
  | c :: rest =>
    if c.isWhitespace then lex rest
    else if c == '"' then do
      let (s, rest') ← lexStr rest ""
      return .str s :: (← lex rest')
    else if c == '\'' then
      -- a character literal: 'c' or '\e'
      match rest with
      | '\\' :: r => do
        let (ch, r') ← escapeOf r
        match r' with
        | '\'' :: after => return .chr ch :: (← lex after)
        | _ => .error "a character literal without its closing quote"
      | ch :: '\'' :: after => return .chr ch :: (← lex after)
      | _ => .error "a character literal we do not read"
    else if c == '~' then do
      let (ds, r) := numChars rest
      return .num ("-" ++ String.ofList ds) :: (← lex r)
    else if c.isDigit then
      if rest.head? == some 'x' then
        let (ds, r) := cs.span fun x => x.isAlphanum || x == '_'
        return .num (String.ofList ds) :: (← lex r)
      else
        let (ds, r) := numChars cs
        return .num (String.ofList ds) :: (← lex r)
    else if c == '.' && (rest.head?.any Char.isAlpha) then
      let (ids, rest') := rest.span isIdChar
      return .id ("." ++ String.ofList ids) :: (← lex rest')
    else if c.isAlpha || c == '_' then
      let (ids, rest') := cs.span isIdChar
      return .id (String.ofList ids) :: (← lex rest')
    else match c, rest with
      | '#', '[' :: r => return .sym "#[" :: (← lex r)
      | '⟨', _ => return .sym "⟨" :: (← lex rest)
      | '⟩', _ => return .sym "⟩" :: (← lex rest)
      | _, _ =>
        if "()[],+-*/%^{}:?·".contains c then return .sym (String.singleton c) :: (← lex rest)
        else .error s!"a character we do not read: {c}"

def startsAtom : Tok → Bool
  | .num _ | .str _ | .chr _ | .id _ => true
  | .sym s => s == "(" || s == "[" || s == "#[" || s == "⟨" || s == "{"

mutual

/-- The reader: precedence climbing over the tokens. -/
partial def pSum (ts : List Tok) : Except String (Tm × List Tok) := do
  let (a, r) ← pProd ts
  goSum a r
where
  goSum (acc : Tm) : List Tok → Except String (Tm × List Tok)
    | Tok.sym "+" :: r => do let (b, r') ← pProd r; goSum (.bin "+" acc b) r'
    | Tok.sym "-" :: r => do let (b, r') ← pProd r; goSum (Tm.bin "-" acc b) r'
    | ts => .ok (acc, ts)

partial def pProd (ts : List Tok) : Except String (Tm × List Tok) := do
  let (a, r) ← pPow ts
  goProd a r
where
  goProd (acc : Tm) : List Tok → Except String (Tm × List Tok)
    | .sym "*" :: r => do let (b, r') ← pPow r; goProd (.bin "*" acc b) r'
    | .sym "/" :: r => do let (b, r') ← pPow r; goProd (.bin "/" acc b) r'
    | .sym "%" :: r => do let (b, r') ← pPow r; goProd (.bin "%" acc b) r'
    | ts => .ok (acc, ts)

partial def pPow (ts : List Tok) : Except String (Tm × List Tok) := do
  let (a, r) ← pUnary ts
  match r with
  | .sym "^" :: r' => do let (b, r'') ← pPow r'; return (.bin "^" a b, r'')
  | _ => return (a, r)

partial def pUnary (ts : List Tok) : Except String (Tm × List Tok) :=
  match ts with
  | .sym "-" :: r => do let (e, r') ← pUnary r; return (.neg e, r')
  | _ => pApp ts

partial def pApp (ts : List Tok) : Except String (Tm × List Tok) := do
  let (h, r) ← pAtom ts
  let (args, r') ← atomsOf r []
  return (if args.isEmpty then h else .app h args, r')

/-- Comma-separated terms up to the closing symbol `close`. -/
partial def pSeq (close : String) (ts : List Tok) : Except String (List Tm × List Tok) :=
  match ts with
  | .sym c :: r => if c == close then .ok ([], r) else go ts
  | _ => go ts
where
  go (ts : List Tok) : Except String (List Tm × List Tok) := do
    let (e, r) ← pSum ts
    match r with
    | .sym "," :: r' => do let (es, r'') ← go r'; return (e :: es, r'')
    | .sym c :: r' => if c == close then return ([e], r') else .error s!"expected {close}"
    | _ => .error s!"expected {close}"

/-- Atoms as arguments, up to the first token that starts none. -/
partial def atomsOf : List Tok → List Tm → Except String (List Tm × List Tok)
  | t :: r, acc => if startsAtom t then do
      let (a, r') ← pAtom (t :: r)
      atomsOf r' (acc ++ [a])
    else .ok (acc, t :: r)
  | [], acc => .ok (acc, [])

/-- `(m)[k]?` (a map lookup), or the parenthesised term itself. -/
partial def lookupOrParen (e : Tm) : List Tok → Except String (Tm × List Tok)
  | Tok.sym "[" :: r2 => do
    let (ks, r3) ← pSeq "]" r2
    match ks, r3 with
    | [k], Tok.sym "?" :: r4 => return (Tm.app (Tm.ident "HashMap.get?") [e, k], r4)
    | _, _ => .error "a lookup we do not read"
  | r => return (e, r)

partial def pAtom (ts : List Tok) : Except String (Tm × List Tok) :=
  match ts with
  | .sym "·" :: .id s :: r => if s.startsWith "." then
      .ok (.hole ((dropChars 1 s).splitOn "."), r) else .ok (.hole [], .id s :: r)
  | .sym "·" :: r => .ok (.hole [], r)
  | .num s :: r => .ok (.num s, r)
  | .str s :: r => .ok (.str s, r)
  | .chr c :: r => .ok (.chr c, r)
  | .id s :: r => .ok (.ident s, r)
  | .sym "(" :: .sym ")" :: r => .ok (.tuple [], r)
  | .sym "(" :: r => do
    let (es, r') ← pSeq ")" r
    let e ← match es with
      | [e] => pure e
      | es => pure (Tm.tuple es)
    -- `(e).name args`: a method call on the parenthesised term
    match r' with
    | Tok.id s :: r2 =>
      if s.startsWith "." then
        match atomsOf r2 [] with
        | .ok (args, r3) => .ok (Tm.method e (dropChars 1 s) args, r3)
        | .error m => .error m
      else lookupOrParen e r'
    | _ => lookupOrParen e r'
  | .sym "[" :: r => do let (es, r') ← pSeq "]" r; return (.list es, r')
  | .sym "#[" :: r => do let (es, r') ← pSeq "]" r; return (.array es, r')
  | .sym "⟨" :: r => do let (es, r') ← pSeq "⟩" r; return (.anon es, r')
  | .sym "{" :: .sym "}" :: r => .ok (.braces, r)
  | _ => .error "a term we do not read"

end

def parseTerm (s : String) : Except String Tm := do
  let ts ← lex (markNegs s.toList none)
  let (t, rest) ← pSum ts
  unless rest.isEmpty do .error "trailing text after the term"
  return t

/-! ## The elaborator: a term at the type the IR gives it -/

/-- The checker does not read this text (not a refusal of the evaluator). -/
def unread {α : Type} (what : String) : EvalM α :=
  refuse "the checker does not read" what

/-- What the checker needs to elaborate a case: the fixture module, the
suite's own module (`Fixtures.Replay.<Suite>`, for helpers such as a
monomorphic instance of a polymorphic function), and the functions and
types by name. -/
structure Ctx where
  mod : String
  suiteMod : String := ""
  fns : Std.HashMap String FnDecl
  types : Std.HashMap String TypeDecl
  /-- how a function of the program is called: `callFn`, or (`--rust-ast`) the Rust tree
  of the function when the backend built and checked one -/
  call : FnDecl → List Val → EvalM Val := callFn

/-- A function named in a case: `name` in the fixture module, in the suite's
module, or as written. -/
def resolveFn (c : Ctx) (name : String) : Option FnDecl :=
  c.fns[s!"{c.mod}.{name}"]? <|> c.fns[s!"{c.suiteMod}.{name}"]? <|> c.fns[name]?

/-- `Float.ofScientific` of a literal's digits and exponent (a decimal or scientific literal: `m * 10^k`). -/
def sciFloat (s : String) : Option Float :=
  let s := (s.replace "_" "").replace "E" "e"
  let (mant, ex) := match s.splitOn "e" with
    | [m] => (m, some (0 : Int))
    | [m, e] => (m, e.toInt?)
    | _ => ("", none)
  let (digits, frac) := match mant.splitOn "." with
    | [i] => (i, 0)
    | [i, f] => (i ++ f, f.length)
    | _ => ("", 0)
  match ex with
  | none => none
  | some e =>
    if digits.isEmpty || !digits.all Char.isDigit then none
    else
      let m := digits.toNat!
      let k : Int := e - frac
      if k < 0 then some (Float.ofScientific m true k.natAbs)
      else some (Float.ofScientific (m * 10 ^ k.toNat) false 0)

/-- The primitive of a binary operator at type `ty`. -/
def binPrim (ty : Ty) (op : String) : Option Prim :=
  let name := match op with
    | "+" => "add" | "-" => "sub" | "*" => "mul" | "/" => "div" | "%" => "mod" | _ => ""
  match ty, op with
  | .nat, "^" => some .nat_pow
  | .nat, _ => match op with
    | "+" => some .nat_add | "-" => some .nat_sub | "*" => some .nat_mul
    | "/" => some .nat_div | "%" => some .nat_mod | _ => none
  | .int, _ => match op with
    | "+" => some .int_add | "-" => some .int_sub | "*" => some .int_mul
    | "/" => some .int_div | "%" => some .int_mod | _ => none
  | .uint b, _ => if name.isEmpty then none else some (.uint b name)
  | .sint b, _ => if name.isEmpty then none else some (.sint b name)
  | .float, _ => match op with
    | "+" => some (.float .add) | "-" => some (.float .sub) | "*" => some (.float .mul)
    | "/" => some (.float .div) | _ => none
  | _, _ => none

/-- The type of a call's result, when the term is a call of a named function. -/
def tyOfTerm (c : Ctx) : Tm → Option Ty
  | .app (.ident f) _ => (resolveFn c f).map (·.ret)
  | .ident f => (resolveFn c f).map (·.ret)
  | _ => none

/-- `Lean`'s `UIntN.pow` (`UInt64.pow` and its siblings) on canonical values. -/
def uintPowLean (bits n e : Nat) : Option Nat :=
  match bits with
  | 8 => some (UInt8.pow (UInt8.ofNat n) e).toNat
  | 16 => some (UInt16.pow (UInt16.ofNat n) e).toNat
  | 32 => some (UInt32.pow (UInt32.ofNat n) e).toNat
  | 64 => some (UInt64.pow (UInt64.ofNat n) e).toNat
  | _ => none

mutual

/-- Elaborate `tm` at type `ty`, evaluating its calls. -/

partial def elabTm (c : Ctx) (ty : Ty) (tm : Tm) : EvalM Val := do
  match tm with
  | .method recv name args => methodVal c recv name args
  | .hole _ => unread "a function where a value is needed"
  | .num s =>
    if s.startsWith "-" then elabTm c ty (.neg (.num (dropChars 1 s)))
    else if s.startsWith "0x" then
      let ds := (dropChars 2 s).replace "_" "" |>.toList
      if ds.isEmpty || !ds.all (fun x => x.isDigit || ('a' ≤ x && x ≤ 'f') || ('A' ≤ x && x ≤ 'F')) then
        unread s!"the numeral {s}"
      else natLit ty (ds.foldl (fun n x => n * 16 + (if x.isDigit then x.toNat - '0'.toNat
        else if 'a' ≤ x && x ≤ 'f' then x.toNat - 'a'.toNat + 10 else x.toNat - 'A'.toNat + 10)) 0)
    else if s.contains '.' || s.contains 'e' || s.contains 'E' then
      match ty with
      | .float => match sciFloat s with
        | some x => pure (.float x)
        | none => unread s!"the scientific literal {s}"
      | _ => unread s!"the scientific literal {s} at {repr ty}"
    else match (s.replace "_" "").toNat? with
      | some n => natLit ty n
      | none => unread s!"the numeral {s}"
  | .neg e =>
    match ty with
    | .int => do return .int (Int.neg (← intOf (← elabTm c ty e)))
    | .sint b => do return (← prim (.sint b "neg") [← elabTm c ty e])
    | .float => do return (← prim (.float .neg) [← elabTm c ty e])
    | _ => unread s!"a negative literal at {repr ty}"
  | .bin op a b =>
    if op == "^" then
      match ty with
      | .nat => do prim .nat_pow [← elabTm c .nat a, ← elabTm c .nat b]
      | .int => do
        -- `Int ^ Nat` is Lean's `Int.pow`
        return .int (Int.pow (← intOf (← elabTm c .int a)) (← natOf (← elabTm c .nat b)))
      | .uint bits => do
        -- `UIntN ^ Nat` is Lean's `UIntN.pow`
        let base ← match (← elabTm c ty a) with
          | .uint _ n => pure n
          | v => failWith s!"a power of {v.describe}"
        match uintPowLean bits base (← natOf (← elabTm c .nat b)) with
        | some n => return .uint bits n
        | none => unread s!"^ at {repr ty}"
      | _ => unread s!"^ at {repr ty}"
    else match binPrim ty op with
      | some p => do prim p [← elabTm c ty a, ← elabTm c ty b]
      | none => unread s!"the operator {op} at {repr ty}"
  | .str s => match ty with
    | .string => pure (.str s)
    | _ => unread "a string at a type that is not String"
  | .chr ch => match ty with
    | .char => pure (.char ch)
    | _ => unread "a character at a type that is not Char"
  | .ident s =>
    match ty, s with
    | .bool, "true" => pure (.bool true)
    | .bool, "false" => pure (.bool false)
    | .option _, "none" => pure (.opt none)
    | .float, "inf" | .float, "Float.inf" => pure (.float Float.inf)
    | .float, "nan" | .float, "Float.nan" => pure (.float Float.nan)
    | .named n _, _ => match c.types[n.toString]? with
      | some (.enum _ cs _) =>
        let ctor := if s.startsWith "." then dropChars 1 s else s
        if cs.contains ctor then pure (.rec_ n ctor []) else unread s!"the name {s} at {n}"
      | some (.union _ _ cs) =>
        let ctor := if s.startsWith "." then dropChars 1 s else s
        match cs.find? (·.name == ctor) with
        | some k => if k.fields.isEmpty then pure (.rec_ n ctor []) else unread s!"the constructor {ctor} takes fields"
        | none => unread s!"the name {s} at {n}"
      | _ => match resolveFn c s with
        | some d => c.call d []
        | none => unread s!"the name {s} at {repr ty}"
    | _, _ => match resolveFn c s with
      | some d => c.call d []
      | none => unread s!"the name {s}"
  | .app (.ident "some") [a] =>
    match ty with
    | .option t => do return .opt (some (← elabTm c t a))
    | _ => unread "some at a type that is not Option"
  | .app (.ident "HashMap.get?") [m, k] =>
    -- the map's type is its function's result type
    match tyOfTerm c m with
    | some (.map kt vt) => do
      let mv ← elabTm c (.map kt vt) m
      let kv ← elabTm c kt k
      prim .map_get [mv, kv]
    | _ => unread "HashMap.get? of a map whose type the checker does not know"
  | .app (.ident "HashMap.ofList") [l] =>
    match ty with
    | .map k v => do prim .map_of_list [← elabTm c (.list (.prod k v)) l]
    | _ => unread "HashMap.ofList at a type that is not a HashMap"
  | .app (.ident f) args =>
    -- a constructor with fields of a tagged union, at its type: `.circle 2`
    let ctorOf : Option (Name × Ctor) := match ty with
      | .named n _ => match c.types[n.toString]? with
        | some (.union _ _ cs) =>
          let name := if f.startsWith "." then dropChars 1 f else f
          (cs.find? (·.name == name)).map (n, ·)
        | _ => none
      | _ => none
    match ctorOf with
    | some (n, k) => do
      if k.fields.length != args.length then unread s!"{f} with {args.length} arguments"
      let vs ← (k.fields.zip args).mapM fun (fd, a) => do pure (fd.name, ← elabTm c fd.ty a)
      return .rec_ n k.name vs
    | none =>
    match resolveFn c f with
    | some d => do
      if d.params.length != args.length then unread s!"{f} with {args.length} arguments"
      let vs ← (d.params.zip args).mapM fun ((_, pt), a) => elabTm c pt a
      c.call d vs
    | none => unread s!"the call of {f}"
  | .app _ _ => unread "a call whose head is not a name"
  | .tuple [] => match ty with
    | .unit => pure .unit
    | _ => unread "() at a type that is not Unit"
  | .tuple [a, b] => match ty with
    | .prod ta tb => do return .prod (← elabTm c ta a) (← elabTm c tb b)
    | _ => unread "a pair at a type that is not a pair"
  | .tuple [x] => elabTm c ty x
  | .tuple (a :: rest) => match ty with
    | .prod ta tb => do return .prod (← elabTm c ta a) (← elabTm c tb (.tuple rest))
    | _ => unread "a tuple at a type that is not a pair"
  | .list es => match ty with
    | .list t => do return .list (← es.mapM (elabTm c t))
    -- a generated case text writes an empty Array as `[]` (the argument is `#[]`)
    | .array t => do
      let vs ← es.mapM (elabTm c t)
      return .array vs.toArray
    | _ => unread "a list at a type that is not List"
  | .array es => match ty with
    | .array t => do
      let vs ← es.mapM (elabTm c t)
      return .array vs.toArray
    | _ => unread "an array at a type that is not Array"
  | .anon es => match ty with
    | .prod ta tb => match es with
      | [a, b] => do return .prod (← elabTm c ta a) (← elabTm c tb b)
      | _ => unread "an anonymous constructor of a pair with other than two fields"
    | .named n _ => match c.types[n.toString]? with
      | some (.struct _ _ fs) =>
        if fs.length != es.length then unread s!"⟨…⟩ with {es.length} fields for {n}"
        else do
          let vs ← (fs.zip es).mapM fun (f, e) => do pure (f.name, ← elabTm c f.ty e)
          return .rec_ n "" vs
      | _ => unread s!"an anonymous constructor of {n}"
    | _ => unread "an anonymous constructor at this type"
  | .braces => match ty with
    | .map _ _ => prim .map_empty []
    | _ => unread "{} at a type that is not a HashMap"
where
  natLit (ty : Ty) (n : Nat) : EvalM Val :=
    match ty with
    | .nat => pure (.nat n)
    | .int => pure (.int n)
    | .uint b => do prim (.uint b "of_nat") [.nat n]
    | .sint b => do prim (.sint b "of_nat") [.nat n]
    | .float => pure (.float (Float.ofNat n))
    | .bounded false => pure (.nat (Leanto.Nat53.ofNat n).val)
    | .bounded true => pure (.int (Leanto.Int53.ofInt n).val)
    | _ => unread s!"a numeral at {repr ty}"
  prim (p : Prim) (args : List Val) : EvalM Val :=
    evalPrim (fun f vs => applyVal f vs) p args

/-- A call of a primitive on values. -/
partial def primV (p : Prim) (args : List Val) : EvalM Val :=
  evalPrim (fun f vs => applyVal f vs) p args

/-- A function `(· .a.b)` of an element: its field path, with `toNat` taking
an unsigned value to its `Nat` (`UIntN.toNat`, by the primitive). -/
partial def holePath (path : List String) (v : Val) : EvalM Val :=
  match path with
  | [] => pure v
  | "toNat" :: rest => do
    let w ← match v with
      | .uint b _ => primV (.uint b "to_nat") [v]
      | .nat _ => pure v
      | _ => unread s!"toNat of {v.describe}"
    holePath rest w
  | f :: rest => do holePath rest (← fieldOf v f)

/-- `recv.name args`, a method of the receiver's type: the Lean function the
method names, on the receiver's value. Only the methods listed here are
read; any other is unread. -/
partial def methodVal (c : Ctx) (recv : Tm) (name : String) (args : List Tm) : EvalM Val := do
  let some rty := tyOfTerm c recv | unread s!"the method {name} of a receiver whose type the checker does not know"
  let rv ← elabTm c rty recv
  match rty, name, args with
  | .map kt vt, "getD", [k, d] => do primV .map_get_d [rv, ← elabTm c kt k, ← elabTm c vt d]
  | .map kt _, "get?", [k] => do primV .map_get [rv, ← elabTm c kt k]
  | .map kt _, "contains", [k] => do primV .map_contains [rv, ← elabTm c kt k]
  | .map _ _, "size", [] => do primV .map_size [rv]
  | .map _ _, "isEmpty", [] => do primV .map_is_empty [rv]
  | .tmap kt vt, "getD", [k, d] => do primV (.tmap .get_d) [rv, ← elabTm c kt k, ← elabTm c vt d]
  | .tmap kt _, "get?", [k] => do primV (.tmap .get) [rv, ← elabTm c kt k]
  | .tmap kt _, "contains", [k] => do primV (.tmap .contains) [rv, ← elabTm c kt k]
  | .tmap _ _, "size", [] => do primV (.tmap .size) [rv]
  | .list _, "length", [] => do primV .list_length [rv]
  | .list _, "map", [.hole path] => do
    let (xs, arr) ← seqOf rv
    return seqVal arr (← xs.mapM (holePath path))
  | .uint b, "toNat", [] => do primV (.uint b "to_nat") [rv]
  | .named _ _, f, [] => fieldOf rv f
  | _, _, _ => unread s!"the method {name} at {repr rty}"

end

/-! ## Encoding a result as the `Enc` instances of `Fixtures/Replay.lean` do -/

def escapeChar (ch : Char) : String :=
  if ch == '"' then "\\\"" else if ch == '\'' then "\\'" else if ch == '\\' then "\\\\"
  else if ch.toNat < 32 then "\\x" ++ toString ch.toNat else String.singleton ch

def quoteStr (s : String) : String := "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

/-- The `Enc` text of a value by its own kind (the same format as `enc`), for a
result whose declared type the checker does not have (a method's result). -/
partial def encDyn (v : Val) : EvalM String :=
  match v with
  | .nat n => pure (toString n)
  | .int i => pure (toString i)
  | .uint _ n => pure (toString n)
  | .sint _ i => pure (toString i)
  | .bool b => pure (if b then "true" else "false")
  | .str s => pure (quoteStr s)
  | .char ch => pure ("'" ++ escapeChar ch ++ "'")
  | .float x => pure (Float.toString x)
  | .list xs => do return "[" ++ ", ".intercalate (← xs.mapM encDyn) ++ "]"
  | .array xs => do return "#[" ++ ", ".intercalate (← xs.toList.mapM encDyn) ++ "]"
  | .opt none => pure "none"
  | .opt (some a) => do return "(some " ++ (← encDyn a) ++ ")"
  | .prod a b => do return "(" ++ (← encDyn a) ++ ", " ++ (← encDyn b) ++ ")"
  | v => refuse s!"a result of {v.describe}" "no Enc mirror for this kind"

partial def enc (ty : Ty) (v : Val) : EvalM String :=
  match ty, v with
  | .nat, .nat n => pure (toString n)
  | .int, .int i => pure (toString i)
  | .bool, .bool b => pure (if b then "true" else "false")
  | .string, .str s => pure (quoteStr s)
  | .char, .char ch => pure ("'" ++ escapeChar ch ++ "'")
  | .uint _, .uint _ n => pure (toString n)
  | .sint _, .sint _ i => pure (toString i)
  | .float, .float x => pure (Float.toString x)
  -- the declared type says which format (`[…]` or `#[…]`); a value of either
  -- kind is that type's (see `Eval.coerce`)
  | .list t, .list xs => do return "[" ++ ", ".intercalate (← xs.mapM (enc t)) ++ "]"
  | .list t, .array xs => do return "[" ++ ", ".intercalate (← xs.toList.mapM (enc t)) ++ "]"
  | .array t, .array xs => do return "#[" ++ ", ".intercalate (← xs.toList.mapM (enc t)) ++ "]"
  | .array t, .list xs => do return "#[" ++ ", ".intercalate (← xs.mapM (enc t)) ++ "]"
  | .option _, .opt none => pure "none"
  | .option t, .opt (some a) => do return "(some " ++ (← enc t a) ++ ")"
  | .prod ta tb, .prod a b => do return "(" ++ (← enc ta a) ++ ", " ++ (← enc tb b) ++ ")"
  | .named n _, .rec_ _ _ fs =>
    -- the two instances `Fixtures/Replay/Regress.lean` writes by hand, mirrored
    -- from their text: `⟨a, b, c⟩` and `⟨a, b⟩`, each field by its own `enc`
    let fields (names : List String) : EvalM String := do
      let vs ← names.mapM fun f => match fs.lookup f with
        | some v => encDyn v
        | none => refuse s!"a field {f} of {n}" "missing"
      return "⟨" ++ ", ".intercalate vs ++ "⟩"
    -- and those of the other suites (`Fixtures/Replay/Spike.lean`, `Lib.lean`,
    -- `Aliasing.lean`, `Classes.lean`)
    if n.toString == "Fixtures.Regress.Wide" then fields ["a", "b", "c"]
    else if n.toString == "Fixtures.Regress.Narrow" then fields ["a", "b"]
    else if n.toString == "Fixtures.Spike.Pair" then fields ["fst", "snd"]
    else if n.toString == "Fixtures.Lib.Order" then fields ["id", "cents", "paid"]
    else if n.toString == "Fixtures.Aliasing.Hold" then fields ["log", "tags", "n"]
    else if n.toString == "Ordering" && fs.isEmpty then match v with
      | .rec_ _ c _ => pure c
      | _ => refuse s!"a result of type {repr ty}" "not a constructor"
    else refuse s!"a result of type {repr ty}" "no Enc mirror for this named type"
  | _, _ => refuse s!"a result of type {repr ty}" "no Enc mirror for this type (a named type has its own Enc instance, or is not encoded)"

/-! ## Coverage: the primitives of the whole fixture IR -/

abbrev PrimUses := Std.HashMap String (Prim × Nat)

mutual

/-- The primitives an expression uses, with the arity of each use. -/
partial def exprPrims (e : Expr) (acc : PrimUses) : PrimUses :=
  match e with
  | .prim op args => args.foldl (fun a x => exprPrims x a) (acc.insert op.name (op, args.length))
  | .call _ args => args.foldl (fun a x => exprPrims x a) acc
  | .apply f args => args.foldl (fun a x => exprPrims x a) (exprPrims f acc)
  | .field x _ => exprPrims x acc
  | .construct _ _ args => args.foldl (fun a (_, x) => exprPrims x a) acc
  | .lambda _ _ body => stmtsPrims body acc
  | _ => acc

partial def stmtsPrims (b : List Stmt) (acc : PrimUses) : PrimUses :=
  b.foldl (fun a st => stmtPrims st a) acc

partial def stmtPrims (st : Stmt) (acc : PrimUses) : PrimUses :=
  match st with
  | .let_ _ _ e | .var_ _ _ e | .return_ e => exprPrims e acc
  | .assign ts => ts.foldl (fun a (_, e) => exprPrims e a) acc
  | .match_ scr _ arms d =>
    let acc := exprPrims scr acc
    let acc := arms.foldl (fun a arm => match arm with | .mk _ _ b => stmtsPrims b a) acc
    match d with
    | some b => stmtsPrims b acc
    | none => acc
  | .if_ c t e => stmtsPrims e (stmtsPrims t (exprPrims c acc))
  | .loop b => stmtsPrims b acc
  | _ => acc

end

/-- Whether the evaluator gives `op` a meaning: its arms run on arguments of
the wrong kind (`undef`), which fails with a type fault, rather than being
refused as having no meaning at all. -/
def primEvaluated (op : Prim) (arity : Nat) : Bool :=
  match (evalPrim (fun _ _ => failWith "no closures") op (List.replicate arity .undef)).run
      (Program.ofModules #[]) |>.run { fuel := 1000 } with
  | .ok _ => true
  | .error e => !(e.kind == .refused && (e.msg.splitOn "not evaluated yet, or its arguments are not of the types it takes").length > 1)

/-! ## The check -/

inductive Outcome where
  | agree
  | disagree (got : String)
  | failed (msg : String)
  | refused (why : String)
  | unread (why : String)

/-- The module of a suite, the fixture module its replayed functions are in. -/
def suiteModule : String → Option String
  | "regress" => some "Fixtures.Regress"
  | "collections" => some "Fixtures.Collections"
  | "numbers" => some "Fixtures.Numbers"
  | "floatColl" => some "Fixtures.FloatColl"
  | "float" => some "Fixtures.Float"
  | "intn" => some "Fixtures.IntN"
  | "semantics" => some "Fixtures.Semantics"
  | "orderedMap" => some "Fixtures.OrderedMap"
  | "uintFloat" => some "Fixtures.UIntFloat"
  | "floatRound" => some "Fixtures.Float"
  | "customList" => some "Fixtures.CustomList"
  | "libraryInstances" => some "Fixtures.LibraryInstances"
  | "cart" => some "Examples.Cart"
  | "spike" => some "Fixtures.Spike"
  | "lib" => some "Fixtures.Lib"
  | "classes" => some "Fixtures.Classes"
  | "updates" => some "Fixtures.Updates"
  | "aliasing" => some "Fixtures.Aliasing"
  | "borrowMove" => some "Fixtures.BorrowMove"
  | "lazyBool" => some "Fixtures.LazyBool"
  | "minimalCore" => some "Fixtures.MinimalCore"
  | _ => none

/-- Run one case: read it, call the function, encode, compare. -/
def runCase (prog : Program) (ctx : Ctx) (text lean : String) : Outcome :=
  match parseTerm text with
  | .error e => .unread e
  | .ok tm =>
    let run : EvalM String := do
      match tm with
      | .app (.ident "HashMap.get?") [m, _] => match tyOfTerm ctx m with
        | some (.map _ vt) => do enc (.option vt) (← elabTm ctx (.option vt) tm)
        | _ => unread "HashMap.get? of a map whose type the checker does not know"
      | .app (.ident f) args =>
        match resolveFn ctx f with
        | some d =>
          if d.params.length != args.length then unread s!"{f} with {args.length} arguments"
          else if !d.typeParams.isEmpty then unread s!"{f} is polymorphic"
          else
            let vs ← (d.params.zip args).mapM fun ((_, pt), a) => elabTm ctx pt a
            enc d.ret (← ctx.call d vs)
        | none => unread s!"the call of {f}"
      | .ident f => match resolveFn ctx f with
        | some d => do enc d.ret (← ctx.call d [])
        | none => unread s!"the name {f}"
      | .method recv name args => do encDyn (← methodVal ctx recv name args)
      | _ => unread "a case that is not a call"
    match (run.run prog).run { fuel := 100000000 } with
    | .ok (got, _) => if got == lean then .agree else .disagree got
    | .error e =>
      let where_ := match e.path with
        | f :: _ => s!" (in {f})"
        | [] => ""
      match e.kind with
      | .refused =>
        if e.msg.startsWith "the checker does not read" then .unread (e.msg ++ where_)
        else .refused (e.msg ++ where_)
      | .failed => .failed (e.msg ++ where_)

/-- The outcome of an evaluation that produced `got`, or faulted. -/
def outcomeOf (lean : String) : Except Fault String → Outcome
  | .ok got => if got == lean then .agree else .disagree got
  | .error e =>
    let where_ := match e.path with
      | f :: _ => s!" (in {f})"
      | [] => ""
    match e.kind with
    | .refused =>
      if e.msg.startsWith "the checker does not read" then .unread (e.msg ++ where_)
      else .refused (e.msg ++ where_)
    | .failed => .failed (e.msg ++ where_)

/-- Run one named case (`tests/vectors/cases.json`): `run which arg` is a
`String → String → String` in `Fixtures.Cases`; its result is Lean's string,
compared directly. -/
def runNamed (prog : Program) (call : FnDecl → List Val → EvalM Val) (d : FnDecl) (which arg lean : String) : Outcome :=
  let run : EvalM String := do
    match ← call d [.str which, .str arg] with
    | .str s => pure s
    | v => refuse s!"{d.name} {which} {arg}" s!"a result of {v.describe}, not a String"
  match (run.run prog).run { fuel := 100000000 } with
  | .ok (got, _) => outcomeOf lean (.ok got)
  | .error e => outcomeOf lean (.error e)

/-- The outcome names a report counts. -/
def Outcome.tag : Outcome → String
  | .agree => "agree" | .disagree _ => "disagree" | .failed _ => "failed"
  | .refused _ => "refused" | .unread _ => "unread"

end IREval

open IREval in
unsafe def main (args : List String) : IO UInt32 := do
  -- `--arg-limit=N` skips the depth cases (`deep.*`, `rec.*`) whose plain
  -- number argument exceeds N: at 20,000-1,000,000 deep they cost minutes
  -- in the interpreter (isort at 20,000 is quadratic), while every other
  -- case in both files takes seconds. Lane `ir` passes it except under
  -- `bin/test --full` (and so in slow.yml's nightly), which omits the flag
  -- and runs the 18 skipped cases; the skipped count is printed either way.
  -- Making the evaluator fast enough to drop the limit instead would mean
  -- replacing its list environment (Eval.lean: scoped trimming by length,
  -- assign-first-binding, closure `env ++ bound` all depend on the list
  -- shape) for a saving only the full/nightly run would see.
  let argLimit : Option Nat :=
    (args.filterMap (fun a => (a.stripPrefix "--arg-limit="))).head?.bind String.toNat?
  let rustAst := args.contains "--rust-ast"
  let goAst := args.contains "--go-ast"
  let javaAst := args.contains "--java-ast"
  let paths := let ps := args.filter (fun a => !a.startsWith "--arg-limit=" && a != "--rust-ast" && a != "--go-ast" && a != "--java-ast")
    if ps.isEmpty then ["../tests/vectors/replay.json", "../tests/vectors/cases.json"] else ps
  Lean.enableInitializersExecution
  let t0 ← IO.monoMsNow
  let env ← Leanto.Cli.loadEnv `Fixtures
  let (mods, errs) ← Leanto.Cli.runCore env (Leanto.Lower.lowerAll false)
  unless errs.isEmpty do
    for e in errs do IO.eprintln e.render
    IO.eprintln "the Fixtures IR does not lower"
    return 1
  let t1 ← IO.monoMsNow
  let prog := Program.ofModules mods
  -- `--rust-ast`: a function the Rust backend built and checked a tree for (Leanto/Backend/Rust.lean,
  -- the trees `chkFn` accepts) runs as that tree (Correctness/Target/Rust/Sem.lean); the rest as the IR.
  -- The vectors then check the tree's meaning against Lean's own results: the semantics of the spelling
  -- table (`Form`), which the proof takes as given.
  let trees : Std.HashMap Lean.Name Leanto.Backend.Rust.Ast.RFn :=
    if rustAst then
      (Leanto.Backend.Rust.generateLog `Fixtures mods (borrow := true)).2.2.foldl
        (fun m rf => m.insert rf.name rf) {}
    else {}
  let rp : Correctness.Target.Rust.RP := fun n => trees[n]?
  -- `--go-ast`: the same for the Go trees (Leanto/Backend/GoAst.lean, Correctness/Target/Go/Sem.lean),
  -- built from this IR; a tree runs when `chkFn` accepts it against its declaration
  let goTrees : Std.HashMap Lean.Name Leanto.Backend.Go.Ast.GFn :=
    if goAst then
      let decls : Std.HashMap Lean.Name FnDecl := mods.foldl (init := {}) fun m md =>
        md.fns.foldl (init := m) fun m f => m.insert f.name f
      (Leanto.Backend.Go.generateAll mods).2.1.foldl (init := {}) fun m (gf, _, _) =>
        match decls[gf.name]? with
        | some d => if Leanto.Backend.Go.Ast.chkFn gf d then m.insert gf.name gf else m
        | none => m
    else {}
  let gp : Correctness.Target.Go.GP := fun n => goTrees[n]?
  -- `--java-ast`: likewise with the Java backend's trees (Leanto/Backend/JavaAst.lean) that `chkFn`
  -- accepts against their declaration, run by Correctness/Target/Java/Sem.lean
  let jtrees : Std.HashMap Lean.Name Leanto.Backend.Java.Ast.JFn :=
    if javaAst then
      (Leanto.Backend.Java.generateLog mods).2.2.foldl (init := {}) fun m jf =>
        match prog.fns[jf.name]? with
        | some d => if Leanto.Backend.Java.Ast.chkFn jf d then m.insert jf.name jf else m
        | none => m
    else {}
  let jp : Correctness.Target.Java.JP := fun n => jtrees[n]?
  let call : FnDecl → List Val → EvalM Val := fun d args => do
    match rp d.name, gp d.name, jp d.name with
    | some rf, _, _ => Correctness.Target.Rust.callR rp (depthBound (← read) (← get).fuel) rf args
    | none, some gf, _ => Correctness.Target.Go.callG gp (depthBound (← read) (← get).fuel) gf args
    | none, none, some jf => Correctness.Target.Java.callJ jp (depthBound (← read) (← get).fuel) jf args
    | none, none, none => callFn d args
  if rustAst then IO.println s!"rust-ast: {trees.size} functions run as their Rust trees, the rest as the IR"
  if goAst then IO.println s!"go-ast: {goTrees.size} functions run as their Go trees, the rest as the IR"
  if javaAst then IO.println s!"java-ast: {jtrees.size} functions run as their Java trees, the rest as the IR"
  let fns : Std.HashMap String FnDecl := mods.foldl (init := {}) fun acc m =>
    m.fns.foldl (init := acc) fun acc f => acc.insert f.name.toString f
  let types : Std.HashMap String TypeDecl := mods.foldl (init := {}) fun acc m =>
    m.types.foldl (init := acc) fun acc t => acc.insert t.name.toString t
  -- per suite (replayed cases) and per prefix (named cases): counts, and
  -- the reasons a case was refused or not read
  let mut counts : Std.HashMap String (Std.HashMap String Nat) := {}
  let mut labels : Array String := #[]
  let mut reasons : Std.HashMap String Nat := {}
  let mut firstText : Std.HashMap String String := {}
  let mut disagreements : Array String := #[]
  let mut failures : Array String := #[]
  let mut refusedCount := 0
  let mut unreadCount := 0
  let mut skipped := 0
  for path in paths do
    let cases ← match Json.parse (← IO.FS.readFile path) with
      | .ok j => match j.getArr? with
        | .ok xs => pure xs
        | .error e => throw (IO.userError s!"{path}: {e}")
      | .error e => throw (IO.userError s!"{path}: {e}")
    for j in cases do
      let overLimit := match argLimit, j.getObjValAs? String "which", j.getObjValAs? String "arg" with
        | some n, .ok which, .ok arg =>
          (which.startsWith "deep." || which.startsWith "rec.") && (arg.toNat?.any (· > n))
        | _, _, _ => false
      if overLimit then
        skipped := skipped + 1
      else
        -- one entry: its label, a text naming it in reports, and its outcome
        let (label, text, o) ←
          match j.getObjValAs? String "which" with
          | .ok which =>
            let arg ← IO.ofExcept (j.getObjValAs? String "arg")
            let lean ← IO.ofExcept (j.getObjValAs? String "result")
            let some d := fns["Fixtures.Cases.run"]?
              | throw (IO.userError "no Fixtures.Cases.run in the Fixtures IR")
            let label := "cases:" ++ (which.splitOn ".").headD which
            pure (label, s!"{which} {arg}", runNamed prog call d which arg lean)
          | .error _ =>
            let suite ← IO.ofExcept (j.getObjValAs? String "suite")
            let text ← IO.ofExcept (j.getObjValAs? String "case")
            let lean ← IO.ofExcept (j.getObjValAs? String "result")
            let some m := suiteModule suite | throw (IO.userError s!"no module for suite {suite}")
            let ctx : Ctx := { mod := m, suiteMod := s!"Fixtures.Replay.{suite.capitalize}", fns, types, call }
            pure (suite, s!"{suite}: {text}", runCase prog ctx text lean)
        unless labels.contains label do
          labels := labels.push label
        counts := counts.insert label ((counts[label]?.getD {}).insert o.tag ((counts[label]?.getD {}).getD o.tag 0 + 1))
        match o with
        | .agree => pure ()
        | .disagree got =>
          disagreements := disagreements.push s!"{text}\n    evaluator: {got}"
        | .failed msg =>
          failures := failures.push s!"{text}: {msg}"
        | .refused why =>
          refusedCount := refusedCount + 1
          let key := "refused: " ++ why
          reasons := reasons.insert key (reasons.getD key 0 + 1)
          if !firstText.contains key then firstText := firstText.insert key text
        | .unread why =>
          unreadCount := unreadCount + 1
          let key := "not read: " ++ why
          reasons := reasons.insert key (reasons.getD key 0 + 1)
          if !firstText.contains key then firstText := firstText.insert key text
  let suiteOrder := ["regress", "collections", "numbers", "floatColl", "float", "floatRound", "intn", "semantics", "orderedMap", "uintFloat", "customList", "libraryInstances"]
  let order := suiteOrder.filter (labels.contains ·) ++ labels.toList.filter (fun l => !suiteOrder.contains l)
  for s in order do
    let c := counts[s]?.getD {}
    let g (k : String) := c.getD k 0
    let total := g "agree" + g "disagree" + g "failed" + g "refused" + g "unread"
    IO.println s!"{s}: {total} cases: {g "agree"} agree, {g "disagree"} disagree, {g "failed"} failed, {g "refused"} refused, {g "unread"} not read"
  match argLimit with
  | some n =>
    unless skipped == 0 do
      IO.println s!"skipped: {skipped} deep/rec named cases with an argument over --arg-limit {n} (rerun without --arg-limit for the rest)"
  | none => pure ()
  let sorted := reasons.toList.toArray.qsort (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1))
  if !sorted.isEmpty then
    IO.println "reasons (count, what):"
    for (r, n) in sorted.toList.take 80 do
      IO.println s!"  {n}  {r}"
      IO.println s!"        e.g. {firstText.getD r ""}"
  for d in disagreements.toList.take 40 do IO.println s!"DISAGREE {d}"
  for f in failures.toList.take 40 do IO.println s!"FAILED {f}"
  unless refusedCount == 0 do
    IO.println s!"FAILED {refusedCount} refused case(s): a construct or primitive the evaluator has no faithful meaning for (see reasons above)"
  unless unreadCount == 0 do
    IO.println s!"FAILED {unreadCount} not-read case(s): a case text the checker does not read (see reasons above)"
  -- coverage of the primitives: every primitive the fixture IR uses
  let uses : PrimUses := mods.foldl (init := {}) fun acc m =>
    m.fns.foldl (init := acc) fun acc f => stmtsPrims f.body acc
  let missing := uses.toList.filter fun (_, (op, n)) => !primEvaluated op n
  IO.println s!"primitives: {uses.size} used in the fixture IR, {uses.size - missing.length} evaluated, {missing.length} not evaluated yet"
  IO.println s!"  not evaluated: {", ".intercalate ((missing.map (·.1)).toArray.qsort (· < ·)).toList}"
  -- the functions that use one of them directly
  let missingNames : Std.HashSet String := missing.foldl (fun acc (k, _) => acc.insert k) {}
  let mut users : Array String := #[]
  for m in mods do
    for f in m.fns do
      if (stmtsPrims f.body {}).toList.any (fun (k, _) => missingNames.contains k) then
        users := users.push f.name.toString
  IO.println s!"functions that use a primitive not evaluated yet: {users.size}"
  for u in users.toList.take 60 do IO.println s!"  {u}"
  unless missing.isEmpty do
    IO.println s!"FAILED {missing.length} primitive(s) used in the fixture IR but not evaluated yet (see above)"
  IO.println s!"lowering {t1 - t0} ms, checking {(← IO.monoMsNow) - t1} ms"
  return if disagreements.isEmpty && failures.isEmpty && refusedCount == 0 &&
      unreadCount == 0 && missing.isEmpty then 0 else 1
