import Lean.Data.Json
import Leanto.Backend.Check.Same
/-!
# TypeScript syntax: a function as a tree, written as text and read back

`X` and `S` are the syntax that generated function bodies use, with nothing left to decide: which operator, which
branch, which name. `X.text` and `S.lines` write a tree, adding only layout and parentheses; `read` reads text as a
JavaScript engine groups it. `readBack` compares the two, and the printer (TSPrint.lean) refuses a function whose text
does not read as the tree it was written from.

`read` accepts only what it knows, and never guesses: anything else is an error.
-/
namespace Leanto.Backend.TypeScript
open Leanto.Backend.Check.Read (X S mapX mapS)

/-- An expression is the tree that the other languages have (Check/Read.lean). Of TypeScript, `123n` is `.int 123 "n"`; a number that
stands for a character, which a comment shows, is a `.chr`; `true`, `false` and `null` are `.sym`; `e as T` is `.cast "T" e`, and `e!`,
which is for `tsc` too, `.cast "" e`. In an object, `...e` is a field without a name whose value is `.dots e`. -/
def X.bool (b : Bool) : X := .sym (if b then "true" else "false")

/-- `x.push(e);` A statement is the others' too: a `decl` says whether it is a `const` or a `let`. -/
def pushS (x : String) (e : X) : S := .run (.call (.mem (.id x) "push") [e])

/-- What the engine sees: no types and no comments. -/
def erase : X → X := mapX fun | .chr n => .int n | .cast _ e => e | e => e

/-! ## Writing -/

def paren (want : Nat) (x : String × Nat) : String := if x.2 < want then s!"({x.1})" else x.1
def quote (s : String) : String := (Lean.Json.str s).compress

/-- How tightly an operator binds. (`^`, `&`, the shifts, `/` and `%` are only in rt.ts.) -/
def prec : String → Option Nat
  | "||" => some 1 | "&&" => some 2 | "^" => some 3 | "&" => some 4 | "===" | "!==" => some 5
  | "<" | "<=" | ">" | ">=" => some 6 | ">>" | ">>>" => some 7 | "+" | "-" => some 8 | "*" | "/" | "%" => some 9 | _ => none

/-- The text, and how tightly it binds: 0 `?:`, then `prec`, 10 `!` and `-`, 11 anything closed. (A form that TypeScript hasn't is no
text that can be read.) -/
partial def X.text (e : X) : String × Nat :=
  let on (p : Nat) (e : X) : String := paren p (X.text e)
  let args (es : List X) : String := ", ".intercalate (es.map fun e => (X.text e).1)
  match e with
  | .id x | .sym x => (x, 11)
  | .int n s => (s!"{n}{s}", 11)
  | .chr n => (if 32 ≤ n && n < 127 then s!"{n} /* '{Char.ofNat n}' */" else toString n, 11)
  | .str s => (quote s, 11)
  | .obj _ fs =>
    let field : String × X → String
      | (_, .dots e) => s!"...{on 11 e}"
      | (f, e) => let v := (X.text e).1; if f == v then f else s!"{f}: {v}"
    (if fs.isEmpty then "{}" else s!"\{ {", ".intercalate (fs.map field)} }", 11)
  | .arr es => (s!"[{args es}]", 11)
  | .dots e => (s!"...{(X.text e).1}", 0)
  | .mem e f => (s!"{on 11 e}.{f}", 11)
  | .idx e i => (s!"{on 11 e}[{(X.text i).1}]", 11)
  | .call f es => (s!"{on 11 f}({args es})", 11)
  | .un "typeof" e => (s!"typeof {on 10 e}", 10)
  | .un "!" e => (s!"!{on 10 e}", 10)
  | .un o e => (s!"{o}{on 11 e}", 10)
  | .bin o a b => let p := (prec o).getD 0; (s!"{on p a} {o} {on (p + 1) b}", p)
  | .cond c a b => (s!"{on 1 c} ? {(X.text a).1} : {(X.text b).1}", 0)
  | .cast "" e => (s!"{on 11 e}!", 11)
  | .cast ty e => (s!"{on 6 e} as {ty}", 6)
  | _ => ("?", 11)

partial def S.lines (s : S) : List String :=
  let inner (b : List S) : List String := (b.flatMap S.lines).map ("  " ++ ·)
  let x (e : X) : String := (X.text e).1
  match s with
  | .decl y t none => [s!"{t} {y};"]
  | .decl y t (some e) => [s!"{t} {y} = {x e};"]
  | .set y e => [s!"{y} = {x e};"]
  | .setAt y i e => [s!"{y}[{x i}] = {x e};"]
  | .run e => [s!"{x e};"]
  | .ret e => [s!"return {x e};"]
  | .cont => ["continue;"]
  | .brk => ["break;"]
  | .block b => ["{"] ++ inner b ++ ["}"]
  | .ifS c a b => [s!"if ({x c}) \{"] ++ inner a ++ (if b.isEmpty then [] else ["} else {"] ++ inner b) ++ ["}"]
  | .switch k cs d =>
    [s!"switch ({x k}) \{"] ++
    (cs.flatMap fun (ns, _, b) =>
      (ns.dropLast.map fun n => s!"  case {x n}:") ++ [s!"  case {x (ns.getLastD (.str ""))}: \{"] ++ (inner b).map ("  " ++ ·) ++ ["  }"]) ++
    ["  default: {"] ++ (inner (d.getD [])).map ("  " ++ ·) ++ ["  }", "}"]
  | .loop b => ["while (true) {"] ++ inner b ++ ["}"]
  | .whileS c b => [s!"while ({x c}) \{"] ++ inner b ++ ["}"]
  -- (no text that can be read)
  | .setF .. => ["?"]

/-! ## Reading: words -/

inductive Tok where
  | word (s : String) | num (n : Nat) | big (n : Nat) | str (s : String) | sym (s : String) | eof
  deriving BEq, Repr, Inhabited

/-- Longest first, as JavaScript reads them; those that generated code never uses are here so that they aren't read as two others. -/
def syms : List String :=
  [">>>=", "...", "===", "!==", "**=", "<<=", ">>=", ">>>", "&&=", "||=", "??=",
   "=>", "==", "!=", "<=", ">=", "&&", "||", "??", "?.", "++", "--", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<", ">>", "**",
   "{", "}", "(", ")", "[", "]", ";", ",", "<", ">", "+", "-", "*", "/", "%", "!", "=", ":", ".", "?", "|", "&", "^"]
/-- (`>>` and `>>>` also end the types inside types: `closing`.) -/
def unused : List String :=
  [">>>=", "**=", "<<=", ">>=", "&&=", "||=", "??=", "==", "!=", "??", "?.", "++", "--", "+=", "-=", "*=", "/=", "%=", "&=", "|=",
   "^=", "<<", "**"]

/-- A letter beyond ASCII: Latin, Greek or Chinese. There are others; a file with one is refused, as is `x₁`, which is no name. -/
def isLetter (c : Char) : Bool :=
  let n := c.toNat
  (0xc0 ≤ n && n ≤ 0x24f && n != 0xd7 && n != 0xf7) || (0x388 ≤ n && n ≤ 0x3ff && n != 0x38b && n != 0x38d && n != 0x3a2 && n != 0x3f6) || (0x4e00 ≤ n && n ≤ 0x9fa5)
def startsWord (c : Char) : Bool := c.isAlpha || c == '_' || c == '$' || isLetter c
def inWord (c : Char) : Bool := startsWord c || c.isDigit

/-- The UTF-16 units of a string literal, after its opening quote, and what follows it. -/
partial def units (acc : Array Nat) : List Char → Except String (Array Nat × List Char)
  | '"' :: r => .ok (acc, r)
  | '\\' :: 'u' :: a :: b :: c :: d :: r => do
    let hex (c : Char) : Except String Nat :=
      if c.isDigit then .ok (c.toNat - 48) else if 'a' ≤ c && c ≤ 'f' then .ok (c.toNat - 87)
      else if 'A' ≤ c && c ≤ 'F' then .ok (c.toNat - 55) else .error "a bad \\u escape"
    units (acc.push ((((← hex a) * 16 + (← hex b)) * 16 + (← hex c)) * 16 + (← hex d))) r
  | '\\' :: c :: r => do
    let n ← match c with
      | '"' | '\\' | '/' => pure c.toNat
      | 'n' => pure 10 | 'r' => pure 13 | 't' => pure 9 | 'b' => pure 8 | 'f' => pure 12
      | _ => throw s!"the escape \\{c}"
    units (acc.push n) r
  | c :: r =>
    let n := c.toNat
    if n == 10 || n == 13 then .error "a line end in a string"
    else if n < 0x10000 then units (acc.push n) r
    else units ((acc.push (0xd800 + (n - 0x10000) / 0x400)).push (0xdc00 + (n - 0x10000) % 0x400)) r
  | [] => .error "a string without an end"
partial def chars (acc : List Char) : List Nat → Except String String
  | [] => .ok (String.ofList acc.reverse)
  | a :: r =>
    if 0xd800 ≤ a && a < 0xdc00 then match r with
      | b :: r => if 0xdc00 ≤ b && b < 0xe000 then chars (Char.ofNat (0x10000 + (a - 0xd800) * 0x400 + (b - 0xdc00)) :: acc) r else .error "half a character"
      | [] => .error "half a character"
    else if 0xdc00 ≤ a && a < 0xe000 then .error "half a character"
    else chars (Char.ofNat a :: acc) r

partial def comment : List Char → Except String (List Char)
  | '*' :: '/' :: r => .ok r
  -- (a line end in a comment counts as one after `return`)
  | '\n' :: _ | '\r' :: _ | '\u2028' :: _ | '\u2029' :: _ => .error "a comment of several lines"
  | _ :: r => comment r
  | [] => .error "a comment without an end"

partial def words (acc : Array Tok) : List Char → Except String (Array Tok)
  | [] => .ok acc
  | '\n' :: r =>
    -- elsewhere a line's end can end a statement (`return`) or change what `<` means
    if acc.back?.all ([.sym ";", .sym "{", .sym "}", .sym ":"].contains ·) then words acc r else .error "a line end inside a statement"
  | ' ' :: r => words acc r
  | '/' :: '*' :: r => do words acc (← comment r)
  | '"' :: r => do
    let (us, r) ← units #[] r
    words (acc.push (.str (← chars [] us.toList))) r
  | c :: r => do
    if c == '0' && r.head? == some 'x' then
      let ds := (r.drop 1).takeWhile fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')
      let rest := r.drop (1 + ds.length)
      let n := ds.foldl (fun n d => n * 16 + (if d.isDigit then d.toNat - 48 else d.toNat - 87)) 0
      let (t, rest) := match rest with | 'n' :: rest => (Tok.big n, rest) | rest => (Tok.num n, rest)
      if ds.isEmpty || 17 < ds.length || rest.head?.any inWord then throw "a number in base 16"
      return ← words (acc.push t) rest
    if c.isDigit then
      let ds := (c :: r).takeWhile Char.isDigit
      let rest := (c :: r).drop ds.length
      if c == '0' && ds.length > 1 then throw "a number that starts with 0"
      let n := ds.foldl (fun n d => n * 10 + (d.toNat - 48)) 0
      let (t, rest) ← match rest with
        | 'n' :: rest => pure (Tok.big n, rest)
        | '.' :: _ => throw "a number with a point"
        | rest => if n < 2 ^ 53 then pure (Tok.num n, rest) else throw s!"{n}, which a JavaScript number can't hold"
      if rest.head?.any inWord then throw "a number next to a name"
      return ← words (acc.push t) rest
    if startsWord c then
      let w := (c :: r).takeWhile inWord
      return ← words (acc.push (.word (String.ofList w))) ((c :: r).drop w.length)
    let some s := syms.find? (·.toList.isPrefixOf (c :: r)) | throw s!"the character {c}"
    if unused.contains s then throw s!"the operator {s}"
    words (acc.push (.sym s)) ((c :: r).drop s.length)

/-- Whether `>` before `t` ends types: TypeScript takes it so when no operand of a comparison can start there, or a call can. -/
def endsTypes : Tok → Bool
  | .word w => ["as", "satisfies", "in", "instanceof"].contains w
  | .sym s => !["{", "[", "!", "-", "+", "<"].contains s
  | .eof => true
  | _ => false
/-- `f(a < b, c > (d))` has no comparisons to TypeScript, but a call of `a` with the types `b` and `c`; and it looks for types
past a bracket that isn't closed, so `a < (c > (d) ? x : y)` is no comparison either. Whether it could take what follows a
`<` for types. This says so of all that it does take for types, and of some that it doesn't. -/
def typesFollow (before : Tok) (depth : Nat) : List Tok → Bool
  | t :: r => match t with
    | .sym s =>
      if (s == "(" || s == "{") && (match before with
        | .word w => !["keyof", "typeof", "readonly", "unique", "infer", "new", "abstract", "asserts"].contains w
        | .num _ | .big _ | .str _ | .sym ")" | .sym "]" | .sym "}" => true
        | _ => false) then false  -- a call
      else if ["(", "[", "{"].contains s then typesFollow t (depth + 1) r
      else if [")", "]", "}"].contains s then depth > 0 && typesFollow t (depth - 1) r
      else if s == ">" || s == ">>" || s == ">>>" then endsTypes (r.headD .eof) || typesFollow t depth r
      else (depth > 0 || ["<", ",", ".", "|", "-", "!", "=>"].contains s) && typesFollow t depth r
    | .eof => false
    | _ => typesFollow t depth r
  | [] => false

/-! ## Reading: expressions and statements -/

structure Pos where
  toks : Array Tok
  at_ : Nat := 0
abbrev R := StateT Pos (Except String)

def peek (k : Nat := 0) : R Tok := do let s ← get; return s.toks[s.at_ + k]?.getD .eof
def next : R Tok := do let t ← peek; modify fun s => { s with at_ := s.at_ + 1 }; return t
def Tok.show : Tok → String
  | .word s | .sym s => s | .num n => toString n | .big n => s!"{n}n" | .str s => quote s | .eof => "the end"
def isSym (s : String) (k : Nat := 0) : R Bool := do return (← peek k) == .sym s
def isWord (s : String) (k : Nat := 0) : R Bool := do return (← peek k) == .word s
def fail {α} (want : String) : R α := do
  let s ← get
  let near := (s.toks.toList.drop (s.at_ - 4)).take 8
  throw s!"{want}, not {(← peek).show} (near: {" ".intercalate (near.map Tok.show)})"
def eat (s : String) : R Unit := do if ← isSym s then discard next else fail s!"expected {s}"
def eatWord (s : String) : R Unit := do if ← isWord s then discard next else fail s!"expected {s}"

/-- Words that can't name a variable in a module. -/
def reservedWords : List String :=
  ["await", "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do", "else", "enum", "export", "extends",
   "false", "finally", "for", "function", "if", "import", "in", "instanceof", "new", "null", "return", "super", "switch", "this", "throw", "true",
   "try", "typeof", "var", "void", "while", "with", "yield", "let", "static", "implements", "interface", "package", "private", "protected",
   "public", "arguments", "eval"]
def varName : R String := do
  match ← peek with
  | .word x => if reservedWords.contains x then fail "expected a name" else discard next; return x
  | _ => fail "expected a name"
/-- A field's name, which any word can be. -/
def fieldName : R String := do match ← next with | .word x => return x | t => throw s!"expected a field's name, not {t.show}"

/-- What `p` reads, between commas, up to `close`. -/
partial def between {α} (p : R α) (close : String) (acc : List α := []) : R (List α) := do
  if ← isSym close then discard next; return acc.reverse
  let x ← p
  if ← isSym "," then
    discard next
    if ← isSym close then fail "expected another part"
    between p close (x :: acc)
  else eat close; return (x :: acc).reverse

/-- In a type, `>>` is two brackets: the first of them is read. -/
def closing : R Tok := do
  let s ← get
  let one (more : String) : R Tok := do set { s with toks := s.toks.set! s.at_ (.sym more) }; return .sym ">"
  match ← peek with
  | .sym ">>" => one ">"
  | .sym ">>>" => one ">>"
  | _ => next
/-- Everything up to the bracket that closes the one just read. -/
partial def skip : List String → R Unit
  | [] => return
  | c :: cs => do
    match ← closing with
    | .eof => throw s!"a type without its {c}"
    | .sym "{" => skip ("}" :: c :: cs)
    | .sym "(" => skip (")" :: c :: cs)
    | .sym "[" => skip ("]" :: c :: cs)
    | .sym "<" => skip (">" :: c :: cs)
    | .sym s => if s == c then skip cs else if ["}", ")", "]", ">"].contains s then throw s!"{s} in a type, where {c} was due" else skip (c :: cs)
    | _ => skip (c :: cs)
/-- A type. The engine ignores it, and so does this: only where it ends matters. -/
partial def type : R Unit := do
  while ← isWord "readonly" do discard next
  if ← isSym "|" then discard next
  match ← next with
  | .word _ =>
    while ← isSym "." do discard next; discard fieldName
    if ← isSym "<" then discard next; skip [">"]
  | .str _ => pure ()
  | .sym "{" => skip ["}"]
  | .sym "[" => skip ["]"]
  | .sym "(" => skip [")"]; if ← isSym "=>" then discard next; type
  | t => throw s!"expected a type, not {t.show}"
  while (← isSym "[") && (← isSym "]" 1) do discard next; discard next
  if ← isSym "|" then type

mutual
partial def cond : R X := do
  let c ← binary 1
  if ← isSym "?" then
    discard next
    let a ← cond
    eat ":"
    return .cond c a (← cond)
  return c
/-- Operators that bind at least as tightly as `p`; those that bind alike group to the left. -/
partial def binary (p : Nat) : R X := do rest p (← unary)
partial def rest (p : Nat) (a : X) : R X := do
  match ← peek with
  | .sym o => match prec o with
    | some q =>
      if q < p then return a
      if o == "<" && typesFollow (.sym "<") 0 ((← get).toks.toList.drop ((← get).at_ + 1)) then fail "comparisons that TypeScript could read as types"
      discard next; rest p (.bin o a (← binary (q + 1)))
    | none => return a
  | .word "as" =>
    if 6 < p then return a
    discard next
    let i := (← get).at_
    type
    -- `as T & b` is a type, and to take `as T` from `a + b as T * c` changes what `*` is of
    if let .sym o ← peek then if o == "&" || (prec o).any (6 < ·) then fail "an operator after a type"
    let s ← get
    rest p (.cast (String.join ((s.toks.toList.take s.at_).drop i |>.map fun | .word w | .sym w => w | _ => "?")) a)
  | _ => return a
partial def unary : R X := do
  if ← isSym "!" then discard next; return .un "!" (← unary)
  if ← isSym "-" then discard next; return .un "-" (← unary)
  if ← isWord "typeof" then discard next; return .un "typeof" (← unary)
  suffixes (← primary)
partial def suffixes (e : X) : R X := do
  match ← peek with
  | .sym "." => discard next; suffixes (.mem e (← fieldName))
  | .sym "[" => discard next; let i ← cond; eat "]"; suffixes (.idx e i)
  | .sym "(" => discard next; suffixes (.call e (← between cond ")"))
  | .sym "!" => discard next; suffixes e
  | _ => return e
partial def primary : R X := do
  match ← peek with
  | .num n => discard next; return .int n
  | .big n => discard next; return .int n "n"
  | .str s => discard next; return .str s
  | .word "true" => discard next; return .sym "true"
  | .word "false" => discard next; return .sym "false"
  | .word "null" => discard next; return .sym "null"
  | .word _ => return .id (← varName)
  | .sym "(" => discard next; let e ← cond; eat ")"; return e
  | .sym "[" => discard next; return .arr (← between (do if ← isSym "..." then discard next; return .dots (← cond) else cond) "]")
  | .sym "{" =>
    discard next
    return .obj "" (← between (do
      if ← isSym "..." then discard next; return ("", .dots (← cond))
      if ← isSym ":" 1 then
        let f ← fieldName
        -- `{ __proto__: e }` sets the prototype, and no field
        if f == "__proto__" then throw "the field __proto__"
        discard next
        return (f, ← cond)
      let x ← varName
      return (x, .id x)) "}")
  | _ => fail "expected an expression"
end

partial def many {α} (p : R α) (close : String) (acc : List α := []) : R (List α) := do
  if ← isSym close then discard next; return acc.reverse
  many p close ((← p) :: acc)

/-- `: T`, if it is there. -/
def typed : R Unit := do if ← isSym ":" then discard next; type

mutual
partial def body : R (List S) := do eat "{"; many stmt "}"
partial def stmt : R S := do
  match ← peek with
  | .sym "{" => return .block (← body)
  | .word "const" => discard next; let x ← varName; typed; eat "="; let e ← cond; eat ";"; return .decl x "const" (some e)
  | .word "let" =>
    discard next; let x ← varName; typed
    if ← isSym "=" then discard next; let e ← cond; eat ";"; return .decl x "let" (some e)
    eat ";"; return .decl x "let" none
  | .word "return" => discard next; let e ← cond; eat ";"; return .ret e
  | .word "continue" => discard next; eat ";"; return .cont
  | .word "break" => discard next; eat ";"; return .brk
  | .word "if" =>
    discard next; eat "("; let c ← cond; eat ")"
    -- (rt.ts leaves the braces out where it returns early)
    if ← isWord "return" then return .ifS c [← stmt] []
    let a ← body
    if ← isWord "else" then discard next; return .ifS c a (← body)
    return .ifS c a []
  | .word "while" =>
    discard next; eat "("; let c ← cond; eat ")"
    let b ← body
    return if c == .sym "true" then .loop b else .whileS c b
  | .word "switch" =>
    discard next; eat "("; let k ← cond; eat ")"; eat "{"
    let cs ← cases
    eatWord "default"; eat ":"
    let d ← body
    eat "}"
    return .switch k cs (some d)
  | .word _ =>
    let x ← varName
    if ← isSym "." then
      discard next; eatWord "push"; eat "("; let e ← cond; eat ")"; eat ";"; return pushS x e
    if ← isSym "[" then
      discard next; let i ← cond; eat "]"; eat "="; let e ← cond; eat ";"; return .setAt x i e
    eat "="; let e ← cond; eat ";"; return .set x e
  | _ => fail "expected a statement"
partial def cases (names : List X := []) : R (List (List X × Option String × List S)) := do
  if ← isWord "case" then
    discard next
    let .str n ← next | throw "a case that isn't a name"
    eat ":"
    let names := names ++ [.str n]
    if ← isWord "case" then cases names else return (names, none, ← body) :: (← cases)
  else if names.isEmpty then return [] else fail "expected a case's statements"
end

/-- A function, as the engine sees it. -/
structure Func where
  name : String
  params : List String
  body : List S
  deriving Repr, Inhabited

def func : R Func := do
  if ← isWord "export" then discard next
  eatWord "function"
  let name ← varName
  if ← isSym "<" then discard next; skip [">"]
  eat "("
  let params ← between (do let x ← varName; eat ":"; type; return x) ")"
  eat ":"; type
  let b ← body
  unless (← peek) == .eof do fail "expected the end"
  return ⟨name, params, b⟩

/-- The function that `text` is, or why it can't be read. -/
def read (text : String) : Except String Func := do (func.run' { toks := ← words #[] text.toList })

/-- `interface N { … }` or `type N = …;`, exported or not: an engine passes over it. -/
def isType (text : String) : Bool :=
  let p : R Unit := do
    if ← isWord "export" then discard next
    let kind ← next
    discard varName
    if ← isSym "<" then discard next; skip [">"]
    match kind with
    | .word "interface" => eat "{"; skip ["}"]
    | .word "type" => eat "="; type; eat ";"
    | _ => throw "neither"
    match ← peek with | .eof => return | _ => throw "more"
  match do p.run' { toks := ← words #[] text.toList } with | .ok _ => true | .error _ => false

/-- Whether what `x` starts with could end types, if `<` came before it. -/
def endsLikeTypes (x : X) : Bool :=
  match words #[] (paren 7 (X.text x)).toList with | .ok ts => endsTypes (ts[0]?.getD .eof) | .error _ => false
/-- `a > b` as `!(a <= b)`, where `b` starts with what could end types. -/
def spelt : X → X := mapX fun | .bin ">" a b => if endsLikeTypes b then .un "!" (.bin "<=" a b) else .bin ">" a b | e => e
def readX (text : String) : Except String X := do (cond.run' { toks := ← words #[] text.toList })
/-- `e`, written so that TypeScript finds no types where it compares; most expressions are already. -/
def clear (e : X) : X :=
  match readX (X.text e).1 with
  | .ok _ => e
  | .error _ => spelt e
/-- `text` is the function `f`, or an error. -/
def readBack (f : Func) (text : String) : Except String Unit := do
  let g ← read text
  let (f, g) := ({ f with body := f.body.map (mapS erase) }, { g with body := g.body.map (mapS erase) })
  unless g.name == f.name && g.params == f.params && Check.Read.oneSs g.body f.body do
    let at_ := (f.body.zip g.body).find? fun (a, b) => !Check.Read.oneS a b
    throw s!"reads as another function{match at_ with | some (a, b) => s!"\nwritten: {repr a}\nread: {repr b}" | none => ""}"

end Leanto.Backend.TypeScript
