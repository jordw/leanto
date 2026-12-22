import Leanto.Backend.Check.Read
/-!
# Reading generated Java

The Java that method bodies are written in (JavaPrint.lean), grouped as Java groups it (Check/Read.lean).
-/
namespace Leanto.Backend.Java
open Leanto.Backend.Check.Read
namespace Read

def lang : Lang where
  syms := [">>>=", "<<=", ">>=", ">>>", "...", "->", "::", "++", "--", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=",
    "(", ")", "[", "]", "{", "}", ",", ":", ".", ";", "?", "=", "+", "-", "*", "/", "%", "&", "|", "^", "~", "<", ">", "!", "@"]
  unused := [">>>=", "<<=", ">>=", "...", "::", "++", "--", "<<", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "@", "[", "]"]
  escapes := ['u', 'r']
  chars := true
  suffixes := ["L"]

def keywords : List String :=
  ["abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class", "const", "continue", "default", "do", "double", "else", "enum",
   "extends", "final", "finally", "float", "for", "goto", "if", "implements", "import", "instanceof", "int", "interface", "long", "native", "new", "package",
   "private", "protected", "public", "return", "short", "static", "strictfp", "super", "switch", "synchronized", "this", "throw", "throws", "transient",
   "try", "void", "volatile", "while", "true", "false", "null", "_"]

/-- A type's name, and its text with its arguments. -/
partial def type : R (String × String) := do
  let rec name : R String := do
    let x ← anyName
    if keywords.contains x && !["boolean", "int", "long"].contains x then fail "expected a type"
    if ← isSym "." then skip1; return x ++ "." ++ (← name) else return x
  let x ← name
  unless ← isSym "<" do return (x, x)
  let rec args (depth : Nat) (acc : String) : R String := do
    let t ← peek
    let more (d : Nat) : R String := do skip1; if d == 0 then return acc ++ t.show else args d (acc ++ t.show)
    match t with
    | .word _ | .sym "." | .sym "," | .sym "?" => more depth
    | .sym "<" => more (depth + 1)
    | .sym ">" => more (depth - 1)
    | .sym ">>" => if depth < 2 then fail "expected a type" else more (depth - 2)
    | .sym ">>>" => if depth < 3 then fail "expected a type" else more (depth - 3)
    | _ => fail "expected a type"
  return (x, x ++ (← args 0 ""))

/-- `(T) e`: what is after the bracket can't go on from a value. -/
def cast? : R (Option String) := do
  let s ← get
  try
    skip1
    let (t, _) ← type
    eat ")"
    let ok := match ← peek with
      | .word w => w != "instanceof" | .int .. | .str _ | .chr _ | .sym "(" => true
      | _ => false
    if ok then return some t
    set s; return none
  catch _ => set s; return none

def grammar : Grammar where
  keywords := keywords
  level
    | .sym s => match s with
      | "||" => some (s, 1) | "&&" => some (s, 2) | "^" => some (s, 3) | "&" => some (s, 4) | "==" | "!=" => some (s, 5) | "<" | "<=" | ">" | ">=" => some (s, 6)
      | ">>>" => some (s, 7) | "+" | "-" => some (s, 8) | "*" | "/" | "%" => some (s, 9) | _ => none
    | _ => none
  once := [5, 6]
  prefixes | .sym "!" => some ("!", 10) | _ => none
  more _ p a := do
    if p > 6 || !(← isWord "instanceof") then return none
    skip1
    let (t, _) ← type
    let y ← match ← peek with | .word x => if keywords.contains x then pure none else (do skip1; return some x) | _ => pure none
    if (grammarLevels.contains (← peek)) then fail "expected no other comparison"
    return some (.isA a [t] y)
  primary self := do
    match ← peek with
    | .int n s => skip1; return .int n s
    | .chr n => skip1; return .chr n
    | .str s => skip1; return .str s
    | .word "true" => skip1; return .id "true"
    | .word "false" => skip1; return .id "false"
    | .word "null" => skip1; return .id "null"
    | .word "new" => skip1; let (t, _) ← type; return .new t (← parts (self 0) ")")
    | .word x => if keywords.contains x then fail "expected a value" else skip1; return .id x
    | .sym "(" =>
      if let some t ← cast? then return .cast t (← self 10)
      match ← parts (self 0) ")" with | [e] => return e | _ => fail "expected one value"
    | _ => fail "expected an expression"
  suffix self a := do
    match ← peek with
    | .sym "." => skip1; return some (.mem a (← anyName))
    | .sym "(" =>
      -- what a function that was passed in returned, and the text of what is wrong with it if it is no such value
      if a == .mem (.id "Rt") "hostResult" then
        skip1
        let e ← self 0
        return some (.call a [e, .str (← textTo [")"])])
      return some (.call a (← parts (self 0) ")"))
    | _ => return none
  choice self a := do
    unless ← isSym "?" do return a
    skip1
    let x ← self 0
    eat ":"
    return .cond a x (← self 0)
where grammarLevels : List Word := ["<", "<=", ">", ">="].map .sym

mutual
partial def block : R (List S) := do
  eat "{"
  let rec go (acc : List S) : R (List S) := do
    if ← isSym "}" then skip1; return acc.reverse
    go ((← stmt) :: acc)
  go []
partial def stmt : R S := do
  let value : R X := do let e ← expr grammar; eat ";"; return e
  match ← peek with
  | .word "return" => skip1; return .ret (← value)
  | .word "continue" => skip1; eat ";"; return .cont
  | .word "while" => skip1; eat "("; eatWord "true"; eat ")"; return .loop (← block)
  | .word "if" => skip1; ifS
  | .word "switch" =>
    skip1; eat "("; let e ← expr grammar; eat ")"; eat "{"
    let cs ← cases
    let d ← if ← isWord "default" then (do skip1; eat "->"; return some (← block)) else pure none
    eat "}"
    return .switch e cs d
  | .word _ =>
    if ← isSym "=" 1 then
      let x ← ident grammar
      skip1
      return .set x (← value)
    let (_, t) ← type
    let x ← ident grammar
    if ← isSym ";" then skip1; return .decl x t none
    eat "="
    return .decl x t (some (← value))
  | _ => fail "expected a statement"
partial def ifS : R S := do
  eat "("; let q ← expr grammar; eat ")"
  let a ← block
  unless ← isWord "else" do return .ifS q a []
  skip1
  if ← isWord "if" then skip1; return .ifS q a [← ifS]
  return .ifS q a (← block)
partial def cases : R (List (List X × Option String × List S)) := do
  unless ← isWord "case" do return []
  skip1
  let rec labels : R (List X) := do
    let (t, _) ← type
    if ← isSym "," then skip1; return .id t :: (← labels) else return [.id t]
  let ls ← labels
  let y ← if ← isSym "->" then pure none else some <$> ident grammar
  if y.isSome && ls.length != 1 then fail "expected no name"
  eat "->"
  return (ls, y, ← block) :: (← cases)
end

def fn : R Fun := do
  if ← isWord "public" then skip1 else eatWord "private"
  eatWord "static"
  discard type
  let name ← ident grammar
  let ps ← parts (do let (_, t) ← type; return (← ident grammar, t)) ")"
  let b ← block
  unless (← peek) == .eof do fail "expected the end"
  return ⟨name, ps, b⟩
def readFn (text : String) : Except String Fun := do
  let toks ← words lang #[] true true 0 text.toList
  -- (a line's end says nothing in Java)
  fn.run' { toks, deep := 1 }
end Read
end Leanto.Backend.Java
