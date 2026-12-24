import Leanto.Backend.Check.Read
/-!
# Reading generated Go

The Go that function bodies are written in (GoPrint.lean), grouped as Go groups it (Check/Read.lean).
-/
namespace Leanto.Backend.Go
open Leanto.Backend.Check.Read
namespace Read

def lang : Lang where
  syms := ["<<=", ">>=", "&^=", "...", "&&", "||", "<-", "++", "--", "==", "!=", "<=", ">=", ":=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<", ">>", "&^",
    "(", ")", "[", "]", "{", "}", ",", ";", ":", ".", "=", "+", "-", "*", "/", "%", "&", "|", "^", "~", "<", ">", "!"]
  unused := ["<<=", ">>=", "&^=", "<-", "++", "--", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<", "&^", "/", "%", "|", "~"]
  escapes := ['U']
  chars := true

def keywords : List String :=
  ["break", "case", "chan", "const", "continue", "default", "defer", "else", "fallthrough", "for", "func", "go", "goto", "if", "import", "interface", "map",
   "package", "range", "return", "select", "struct", "switch", "type", "var"]

/-- A type's name without its arguments, and its text. -/
partial def type : R (String × String) := do
  match ← peek with
  | .sym "*" => skip1; let (x, t) ← type; return (x, "*" ++ t)
  | .sym "[" => skip1; eat "]"; let (_, t) ← type; return ("[]", "[]" ++ t)
  | .word "func" =>
    skip1
    let ps ← parts (Prod.snd <$> type) ")"
    let (_, r) ← type
    return ("func", s!"func({",".intercalate ps}){r}")
  | .word x =>
    if keywords.contains x then fail "expected a type"
    skip1
    let x ← if ← isSym "." then (do skip1; return x ++ "." ++ (← anyName)) else pure x
    if ← isSym "[" then
      let as ← parts (Prod.snd <$> type) "]"
      return (x, s!"{x}[{",".intercalate as}]")
    return (x, x)
  | _ => fail "expected a type"
def try? {α} (p : R α) : R (Option α) := do
  let s ← get
  try return some (← p) catch _ => set s; return none

def grammar : Grammar where
  keywords := keywords
  level
    | .sym s => match s with
      | "||" => some (s, 1) | "&&" => some (s, 2) | "==" | "!=" | "<" | "<=" | ">" | ">=" => some (s, 3)
      | "+" | "-" | "^" => some (s, 4) | "*" | ">>" | "&" => some (s, 5) | _ => none
    | _ => none
  once := [3]
  prefixes | .sym "!" => some ("!", 6) | .sym "*" => some ("*", 6) | .sym "&" => some ("&", 6) | .sym "-" => some ("-", 6) | _ => none
  primary self := do
    -- `T{` is a value unless a block is due
    let literal : R Bool := do let s ← get; return (← isSym "{") && (s.deep > 0 || !s.bare)
    let fields (t : String) : R X := do return .obj t (← parts (do let f ← anyName; eat ":"; return (f, ← self 0)) "}")
    match ← peek with
    | .int n _ => skip1; return .int n
    | .chr n => skip1; return .chr n
    | .str s => skip1; return .str s
    | .sym "(" => match ← parts (self 0) ")" with | [e] => return e | _ => fail "expected one value"
    | .sym "[" =>
      let (_, t) ← type
      match ← fields t with | .obj t [] => return .obj t [] | _ => fail "expected no elements"
    | .word x =>
      if keywords.contains x then fail "expected a value"
      if x == "rt" then
        let s ← get
        skip1; eat "."
        let f ← anyName
        let x := "rt." ++ f
        if f == "Is" then
          let [(t, _)] ← parts type "]" | fail "expected one type"
          let [e] ← parts (self 0) ")" | fail "expected one value"
          return .isA e [t] none
        -- its type arguments, which Go checks
        if ← isSym "[" then discard <| parts type "]"
        if ← literal then return ← fields x
        unless ← isSym "(" do set s; fail "expected a call"
        return .id x
      if ← isSym "[" 1 then
        let generic : R String := do
          let (t, _) ← type
          unless ← literal do fail "expected {"
          return t
        if let some t ← try? generic then return ← fields t
      skip1
      if ← literal then return ← fields x
      return .id x
    | _ => fail "expected an expression"
  suffix self a := do
    match ← peek with
    | .sym "." =>
      skip1
      if ← isSym "(" then
        if ← isWord "type" 1 then skip1; skip1; eat ")"; return some (.cast "type" a)
        let [(t, _)] ← parts type ")" | fail "expected one type"
        return some (.cast t a)
      return some (.mem a (← anyName))
    | .sym "(" => return some (.call a (← parts (do let e ← self 0; if ← isSym "..." then skip1; return .dots e else return e) ")"))
    | .sym "[" => match ← parts (self 0) "]" with | [i] => return some (.idx a i) | _ => fail "expected one index"
    | _ => return none

/-- An expression before a block. -/
def header : R X := do
  modify ({ · with bare := true })
  let e ← expr grammar
  modify ({ · with bare := false })
  return e
mutual
partial def block : R (List S) := do
  eat "{"
  let b ← lines
  line; eat "}"
  return b
partial def lines (acc : List S := []) : R (List S) := do
  if [Word.sym "}", .word "case", .word "default", .eof].contains (← tok).w then return acc.reverse
  line
  lines ((← stmt) :: acc)
partial def stmt : R S := do
  match ← peek with
  | .word "return" => skip1; return .ret (← expr grammar)
  | .word "continue" => skip1; return .cont
  | .word "for" => skip1; return .loop (← block)
  | .sym "{" => return .block (← block)
  | .word "var" =>
    skip1
    let x ← ident grammar
    let (_, t) ← type
    if ← isSym "=" then skip1; return .decl x t (some (← expr grammar))
    return .decl x t none
  | .word "if" => skip1; ifS
  | .word "switch" =>
    skip1
    let y ← if ← isSym ":=" 1 then (do let y ← ident grammar; skip1; return some y) else pure none
    let e ← header
    let (e, ofType) := match e with | .cast "type" e => (e, true) | e => (e, false)
    if y.isSome && !ofType then fail "expected a switch on a type"
    -- in each case the name is the value
    let named (b : List S) : List S := match y with | some y => .decl y "" (some e) :: b | none => b
    eat "{"
    let cs ← cases ofType
    line; eatWord "default"; eat ":"
    let d ← lines
    line; eat "}"
    return .switch e (cs.map fun (ls, b) => (ls, none, named b)) (some (named d))
  | .word x =>
    -- `panic("…")`: what comes of it isn't told
    if x == "panic" && (← isSym "(" 1) then skip1; return .run (.call (.id "panic") (← parts (expr grammar) ")"))
    if ← isSym ":=" 1 then let x ← ident grammar; skip1; return .decl x "" (some (← expr grammar))
    if ← isSym "=" 1 then
      let x ← ident grammar
      skip1
      let e ← expr grammar
      return if x == "_" then .decl x "" (some e) else .set x e
    if (← isSym "." 1) && (← isSym "=" 3) then
      let x' ← ident grammar
      skip1
      let f ← anyName
      skip1
      return .setF x' f (← expr grammar)
    fail s!"expected a statement, not one of {x}"
  | _ => fail "expected a statement"
partial def ifS : R S := do
  -- `if y, ok := e.(T); ok {`: `y` is there in both branches, and not after them
  let test ← if ← isSym "," 1 then (do
      let y ← ident grammar
      skip1; eatWord "ok"; eat ":="
      let .cast t e ← expr grammar | fail "expected a type assertion"
      if t == "type" then fail "expected a type"
      eat ";"; eatWord "ok"
      return some (X.isA e [t] (if y == "_" then none else some y)))
    else pure none
  let q ← match test with | some q => pure q | none => header
  let a ← block
  let b ← if ← isWord "else" then (do skip1; if ← isWord "if" then (do skip1; return [← ifS]) else block) else pure []
  return if test.isSome then .block [.ifS q a b] else .ifS q a b
partial def cases (ofType : Bool) : R (List (List X × List S)) := do
  unless (← tok).w == .word "case" do return []
  line; skip1
  let rec labels : R (List X) := do
    let (x, _) ← type
    if ← isSym "," then skip1; return .id x :: (← labels) else return [.id x]
  let ls ← labels
  eat ":"
  return (ls, ← lines) :: (← cases ofType)
end

def fn : R Fun := do
  line
  eatWord "func"
  let name ← ident grammar
  let ps ← parts (do let x ← ident grammar; return (x, (← type).2)) ")"
  discard type
  let b ← block
  unless (← tok).w == .eof do fail "expected the end"
  return ⟨name, ps, b⟩
def readFn (text : String) : Except String Fun := run lang fn text
end Read
end Leanto.Backend.Go
