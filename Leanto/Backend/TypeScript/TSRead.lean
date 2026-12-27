import Leanto.Backend.Check.Same
import Leanto.Backend.TypeScript.TSSyntax
/-!
# Reading generated TypeScript

The TypeScript that function bodies and rt.ts are written in (TSSyntax.lean), grouped as a JavaScript engine groups it (Check/Read.lean).
Types are passed over, as the engine does: only where one ends matters.
-/
namespace Leanto.Backend.TypeScript
open Leanto.Backend.Check.Read
namespace Read

def lang : Lang where
  syms := [">>>=", "...", "===", "!==", "**=", "<<=", ">>=", ">>>", "&&=", "||=", "??=",
    "=>", "==", "!=", "<=", ">=", "&&", "||", "??", "?.", "++", "--", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<", ">>", "**",
    "{", "}", "(", ")", "[", "]", ";", ",", "<", ">", "+", "-", "*", "/", "%", "!", "=", ":", ".", "?", "|", "&", "^"]
  -- (`>>` and `>>>` also end the types inside types: `closing`)
  unused := [">>>=", "**=", "<<=", ">>=", "&&=", "||=", "??=", "==", "!=", "??", "?.", "++", "--", "+=", "-=", "*=", "/=", "%=", "&=", "|=",
    "^=", "<<", "**"]
  escapes := ['u', 'r', 'b', 'f', '/']
  suffixes := ["n"]
  inWord := inWord
  comments := true

/-- The words of `text`. A line ends only where that says nothing: elsewhere it can end a statement (`return`), or change what `<` means. -/
def tokens (text : String) : Except String (Array Tok) := do
  let ts ← words lang #[] true true 0 text.toList
  for (a, b) in ts.toList.zip (ts.toList.drop 1) do
    if b.first && !([";", "{", "}", ":"].map .sym).contains a.w then throw s!"a line end inside a statement, after {a.w.show}"
  return ts
def run {α} (p : R α) (text : String) : Except String α := do p.run' { toks := ← tokens text, deep := 1 }

/-! ## Types -/

/-- Whether `>` before `t` ends types: TypeScript takes it so when no operand of a comparison can start there, or a call can. -/
def endsTypes : Word → Bool
  | .word w => ["as", "satisfies", "in", "instanceof"].contains w
  | .sym s => !["{", "[", "!", "-", "+", "<"].contains s
  | .eof => true
  | _ => false
/-- `f(a < b, c > (d))` has no comparisons to TypeScript, but a call of `a` with the types `b` and `c`; and it looks for types
past a bracket that isn't closed, so `a < (c > (d) ? x : y)` is no comparison either. Whether it could take what follows a
`<` for types. This says so of all that it does take for types, and of some that it doesn't. -/
def typesFollow (before : Word) (depth : Nat) : List Word → Bool
  | t :: r => match t with
    | .sym s =>
      if (s == "(" || s == "{") && (match before with
        | .word w => !["keyof", "typeof", "readonly", "unique", "infer", "new", "abstract", "asserts"].contains w
        | .int .. | .str _ | .sym ")" | .sym "]" | .sym "}" => true
        | _ => false) then false  -- a call
      else if ["(", "[", "{"].contains s then typesFollow t (depth + 1) r
      else if [")", "]", "}"].contains s then depth > 0 && typesFollow t (depth - 1) r
      else if s == ">" || s == ">>" || s == ">>>" then endsTypes (r.headD .eof) || typesFollow t depth r
      else (depth > 0 || ["<", ",", ".", "|", "-", "!", "=>"].contains s) && typesFollow t depth r
    | .eof => false
    | _ => typesFollow t depth r
  | [] => false

/-- In a type, `>>` is two brackets: the first of them is read. -/
def closing : R Word := do
  let s ← get
  let one (more : String) : R Word := do set { s with toks := s.toks.modify s.at_ ({ · with w := .sym more }) }; return .sym ">"
  match ← peek with
  | .sym ">>" => one ">"
  | .sym ">>>" => one ">>"
  | w => skip1; return w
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
partial def type : R Unit := do
  while ← isWord "readonly" do skip1
  if ← isSym "|" then skip1
  let w ← peek
  skip1
  match w with
  | .word _ =>
    while ← isSym "." do skip1; discard anyName
    if ← isSym "<" then skip1; skip [">"]
  | .str _ => pure ()
  | .sym "{" => skip ["}"]
  | .sym "[" => skip ["]"]
  | .sym "(" => skip [")"]; if ← isSym "=>" then skip1; type
  | w => throw s!"expected a type, not {w.show}"
  while (← isSym "[") && (← isSym "]" 1) do skip1; skip1
  if ← isSym "|" then type
/-- `: T`, if it is there. -/
def typed : R Unit := do if ← isSym ":" then skip1; type
/-- `<A, B>`, if it is there. -/
def generic : R Unit := do if ← isSym "<" then skip1; skip [">"]

/-! ## Expressions and statements -/

def grammar : Grammar where
  keywords := reservedWords
  level | .sym o => (prec o).map (o, ·) | _ => none
  once := []
  prefixes | .sym "!" => some ("!", 10) | .sym "-" => some ("-", 10) | .word "typeof" => some ("typeof", 10) | _ => none
  more _ p a := do
    if 6 < p then return none
    if (← isSym "<") && typesFollow (.sym "<") 0 (((← get).toks.toList.drop ((← get).at_ + 1)).map (·.w)) then fail "comparisons that TypeScript could read as types"
    unless ← isWord "as" do return none
    skip1
    type
    -- `as T & b` is a type, and to take `as T` from `a + b as T * c` changes what `*` is of
    if let .sym o ← peek then if o == "&" || (prec o).any (6 < ·) then fail "an operator after a type"
    return some (.cast "" a)
  primary self := do
    match ← peek with
    | .int n s => if s == "" && 2 ^ 53 ≤ n then fail "expected a number that JavaScript can hold" else skip1; return .int n s
    | .str s => skip1; return .str s
    | .word "true" => skip1; return .sym "true"
    | .word "false" => skip1; return .sym "false"
    | .word "null" => skip1; return .sym "null"
    | .word x => if reservedWords.contains x then fail "expected a value" else skip1; return .id x
    | .sym "(" => match ← parts (self 0) ")" with | [e] => return e | _ => fail "expected one value"
    | .sym "[" => return .arr (← parts (do if ← isSym "..." then skip1; return .dots (← self 0) else self 0) "]")
    | .sym "{" => return .obj "" (← parts (do
      if ← isSym "..." then skip1; return ("", .dots (← self 0))
      -- `f` alone is `f: f`
      let f ← anyName
      -- (`{ __proto__: e }` sets the prototype, and no field)
      if f == "__proto__" then fail "expected another field than __proto__"
      if ← isSym ":" then skip1; return (f, ← self 0)
      if reservedWords.contains f then fail "expected :"
      return (f, .id f)) "}")
    | _ => fail "expected an expression"
  suffix self a := do
    match ← peek with
    | .sym "." => skip1; return some (.mem a (← anyName))
    | .sym "[" => match ← parts (self 0) "]" with | [i] => return some (.idx a i) | _ => fail "expected one index"
    | .sym "(" => return some (.call a (← parts (self 0) ")"))
    | .sym "!" => skip1; return some a
    | _ => return none
  choice self c := do
    unless ← isSym "?" do return c
    skip1
    let a ← self 0
    eat ":"
    return .cond c a (← self 0)

mutual
partial def block : R (List S) := do
  eat "{"
  let rec go (acc : List S) : R (List S) := do
    if ← isSym "}" then skip1; return acc.reverse
    go ((← stmt) :: acc)
  go []
partial def stmt : R S := do
  let value : R X := do let e ← expr grammar; eat ";"; return e
  let asked : R X := do eat "("; let e ← expr grammar; eat ")"; return e
  let decl (kind : String) : R S := do
    let x ← ident grammar; typed
    if kind == "let" && (← isSym ";") then skip1; return .decl x kind none
    eat "="; return .decl x kind (some (← value))
  match ← peek with
  | .sym "{" => return .block (← block)
  | .word "const" => skip1; decl "const"
  | .word "let" => skip1; decl "let"
  | .word "return" => skip1; return .ret (← value)
  | .word "continue" => skip1; eat ";"; return .cont
  | .word "break" => skip1; eat ";"; return .brk
  | .word "if" =>
    skip1; let c ← asked
    -- (rt.ts leaves the braces out where it returns early)
    if ← isWord "return" then return .ifS c [← stmt] []
    let a ← block
    unless ← isWord "else" do return .ifS c a []
    skip1; return .ifS c a (← block)
  | .word "while" =>
    skip1; let c ← asked
    let b ← block
    return if c == .sym "true" then .loop b else .whileS c b
  | .word "switch" =>
    skip1; let k ← asked; eat "{"
    let cs ← cases
    eatWord "default"; eat ":"
    let d ← block
    eat "}"
    return .switch k cs (some d)
  | .word _ =>
    let x ← ident grammar
    if ← isSym "." then
      skip1; eatWord "push"
      unless ← isSym "(" do fail "expected ("
      let [e] ← parts (expr grammar) ")" | fail "expected one value"
      eat ";"; return pushS x e
    if ← isSym "[" then
      let [i] ← parts (expr grammar) "]" | fail "expected one index"
      eat "="; return .setAt x i (← value)
    eat "="; return .set x (← value)
  | _ => fail "expected a statement"
partial def cases (names : List X := []) : R (List (List X × Option String × List S)) := do
  unless ← isWord "case" do if names.isEmpty then return [] else fail "expected a case's statements"
  skip1
  let .str n ← peek | fail "expected a name"
  skip1; eat ":"
  let names := names ++ [.str n]
  if ← isWord "case" then cases names else return (names, none, ← block) :: (← cases)
end

/-- `p` and no more. -/
def all {α} (p : R α) : R α := do let a ← p; if (← peek) == .eof then return a else fail "expected the end"
def func : R Func := do
  if ← isWord "export" then skip1
  eatWord "function"
  let name ← ident grammar
  generic
  unless ← isSym "(" do fail "expected ("
  let params ← parts (do let x ← ident grammar; eat ":"; type; return x) ")"
  eat ":"; type
  return ⟨name, params, ← block⟩
end Read

/-- The function that `text` is, or why it can't be read. -/
def read (text : String) : Except String Func := Read.run (Read.all Read.func) text

/-- `interface N { … }` or `type N = …;`, exported or not: an engine passes over it. -/
def isType (text : String) : Bool :=
  (Read.run (Read.all do
    if ← isWord "export" then skip1
    let kind ← peek
    skip1; discard (ident Read.grammar); Read.generic
    match kind with
    | .word "interface" => eat "{"; Read.skip ["}"]
    | .word "type" => eat "="; Read.type; eat ";"
    | _ => fail "expected a type's declaration") text).isOk

/-- Whether what `x` starts with could end types, if `<` came before it. -/
def endsLikeTypes (x : X) : Bool :=
  match Read.tokens (paren 7 (X.text x)) with | .ok ts => Read.endsTypes ((ts[0]?.map (·.w)).getD .eof) | .error _ => false
/-- `a > b` as `!(a <= b)`, where `b` starts with what could end types. -/
def spelt : X → X := mapX fun | .bin ">" a b => if endsLikeTypes b then .un "!" (.bin "<=" a b) else .bin ">" a b | e => e
/-- `e`, written so that TypeScript finds no types where it compares; most expressions are already. -/
def clear (e : X) : X := if (Read.run (expr Read.grammar) (X.text e).1).isOk then e else spelt e

/-- `text` is the function `f`, or an error. -/
def readBack (f : Func) (text : String) : Except String Unit := do
  let g ← read text
  let (f, g) := ({ f with body := f.body.map (mapS erase) }, { g with body := g.body.map (mapS erase) })
  unless g.name == f.name && g.params == f.params && oneSs g.body f.body do
    let at_ := (f.body.zip g.body).find? fun (a, b) => !oneS a b
    throw s!"reads as another function{match at_ with | some (a, b) => s!"\nwritten: {repr a}\nread: {repr b}" | none => ""}"

end Leanto.Backend.TypeScript
