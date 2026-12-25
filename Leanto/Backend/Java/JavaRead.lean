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
  unused := [">>>=", "<<=", ">>=", "...", "::", "++", "--", "<<", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "[", "]"]
  escapes := ['u', 'r']
  chars := true
  suffixes := ["L"]

def keywords : List String :=
  ["abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class", "const", "continue", "default", "do", "double", "else", "enum",
   "extends", "final", "finally", "float", "for", "goto", "if", "implements", "import", "instanceof", "int", "interface", "long", "native", "new", "package",
   "private", "protected", "public", "return", "short", "static", "strictfp", "super", "switch", "synchronized", "this", "throw", "throws", "transient",
   "try", "void", "volatile", "while", "true", "false", "null", "_", "var", "yield", "record"]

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

/-- `(T) e`, with `T`'s arguments: what is after the bracket can't go on from a value. -/
def cast? : R (Option String) := do
  let s ← get
  try
    skip1
    let (_, t) ← type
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
  prefixes | .sym "!" => some ("!", 10) | .sym "~" => some ("~", 10) | _ => none
  more _ p a := do
    if p > 6 || !(← isWord "instanceof") then return none
    skip1
    let (_, t) ← type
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
    | .word "new" => skip1; let (_, t) ← type; return .new t (← parts (self 0) ")")
    | .word x =>
      if keywords.contains x then fail "expected a value"
      skip1
      -- a function
      if ← isSym "->" then skip1; return .obj "lambda" [(x, ← self 0)]
      return .id x
    | .sym "(" =>
      if let some t ← cast? then return .cast t (← self 10)
      match ← parts (self 0) ")" with | [e] => return e | _ => fail "expected one value"
    | _ => fail "expected an expression"
  suffix self a := do
    match ← peek with
    | .sym "." => skip1; return some (.mem a (← anyName))
    | .sym "(" =>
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
  | .word "throw" => skip1; return .run (.call (.id "throw") [← value])
  | .sym "{" => return .block (← block)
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
  if ← isWord "throw" then return .ifS q [← stmt] []
  let a ← block
  unless ← isWord "else" do return .ifS q a []
  skip1
  if ← isWord "if" then skip1; return .ifS q a [← ifS]
  return .ifS q a (← block)
partial def cases : R (List (List X × Option String × List S)) := do
  unless ← isWord "case" do return []
  skip1
  let rec labels : R (List X) := do
    let (_, t) ← type
    if ← isSym "," then skip1; return .id t :: (← labels) else return [.id t]
  let ls ← labels
  let y ← if ← isSym "->" then pure none else some <$> ident grammar
  if y.isSome && ls.length != 1 then fail "expected no name"
  eat "->"
  return (ls, y, ← block) :: (← cases)
end

/-! ## A file -/

/-- A record: its name in the file's class, the interface that it is of, its type parameters, its components with their types, and what
its constructor does with them first. -/
structure Class where
  name : String
  of : Option String := none
  params : List String := []
  fields : List (String × String) := []
  checks : List S := []
/-- A method, with what it returns, and whether other files can call it. -/
structure Method where
  fn : Fun
  gives : String
  shown : Bool
structure Parts where
  /-- `a.b.Outer` -/
  path : String
  outer : String
  numbers : List (String × Int) := []
  classes : List Class := []
  /-- the interfaces, each of some records -/
  unions : List String := []
  enums : List (String × List String) := []
  fns : List Method := []

/-- The text without its comments. In one Java reads `\\u` too, so there is no `\\`; and in a literal that could be its end. -/
partial def uncomment (acc : List Char) : List Char → Except String (List Char)
  | [] => .ok acc.reverse
  | '/' :: '/' :: r => do
    let c := r.takeWhile (· != '\n')
    if c.contains '\\' then throw "a \\ in a comment"
    uncomment acc (r.drop c.length)
  | '/' :: '*' :: r => do
    let rec go : List Char → Except String (List Char)
      | '*' :: '/' :: r => .ok r
      | '\\' :: _ => .error "a \\ in a comment"
      | _ :: r => go r
      | [] => .error "a comment without an end"
    uncomment (' ' :: acc) (← go r)
  | c :: r => if c == '"' || c == '\'' then literal c (c :: acc) r else uncomment (c :: acc) r
where literal (q : Char) (acc : List Char) : List Char → Except String (List Char)
  | '\\' :: 'u' :: r => do
    let n ← hex (r.take 4)
    if [10, 13, 34, 39, 92].contains n then throw "a \\u that is read as a word"
    literal q ('u' :: '\\' :: acc) r
  | '\\' :: c :: r => literal q (c :: '\\' :: acc) r
  | c :: r => if c == q then uncomment (c :: acc) r else literal q (c :: acc) r
  | [] => .error "a literal without an end"

def eatWords (ws : List String) : R Unit := ws.forM eatWord
/-- A name that is no word of Java's, nor of a type that the code uses. -/
def own (reserved : List String) : R String := do
  let x ← ident grammar
  if reserved.contains x then throw s!"the name {x}"
  return x
/-- `<A, B>` -/
def typeParams (reserved : List String) : R (List String) := do
  unless ← isSym "<" do return []
  parts (own reserved) ">"
def fields : R (List (String × String)) := parts (do let (_, t) ← type; return (← ident grammar, t)) ")"
/-- What follows `record`. -/
def record (reserved : List String) (of : Option String) : R Class := do
  let x ← own reserved
  let ps ← typeParams reserved
  let fs ← fields
  let mut c : Class := { name := match of with | some n => n ++ "." ++ x | none => x, of, params := ps, fields := fs }
  if let some n := of then
    eatWord "implements"
    let (n', _) ← type
    unless n' == n do throw s!"{c.name}: of {n'}"
  eat "{"
  -- (says nothing of what the constructor does: javac is not to warn of its casts)
  let quiet ← isSym "@"
  if quiet then
    skip1; eatWord "SuppressWarnings"; eat "("
    let .str "unchecked" ← peek | fail "expected \"unchecked\""
    skip1; eat ")"
    unless ← isWord "public" do fail "expected public"
  if ← isWord "public" then
    skip1
    let y ← ident grammar
    unless y == x do throw s!"{c.name}: the constructor {y}"
    let b ← block
    unless b.all (fun s => match s with | .ifS _ [.run (.call (.id "throw") _)] [] => true | _ => false) do throw s!"{c.name}: its constructor does something else than checking"
    c := { c with checks := b }
  eat "}"
  return c
/-- A number that has a name. -/
def number : R (String × Int) := do
  let x ← own []
  eat "="
  let neg : R Int := do if ← isSym "-" then skip1; return -1 else return 1
  let v ← if ← isWord "new" then (do
      eatWords ["new", "BigInteger"]; eat "("
      let .str s ← peek | fail "expected a number"
      skip1
      match s.toInt? with | some i => if toString i == s then pure i else fail "expected a number" | none => fail "expected a number")
    else (do
      eatWord "BigInteger"; eat "."; eatWord "valueOf"; eat "("
      let i ← neg
      let .int n s ← peek | fail "expected a number"
      skip1
      -- (what no `int` or `long` is, is no Java)
      unless n < (if s == "L" then 2 ^ 63 else 2 ^ 31) do fail "expected a smaller number"
      return i * n)
  eat ")"; eat ";"
  return (x, v)
/-- What is in the file's class. -/
partial def items (reserved : List String) (p : Parts) : R Parts := do
  if ← isSym "}" then skip1; return p
  let shown ← if ← isWord "public" then pure true else if ← isWord "private" then pure false else fail "expected public or private"
  skip1
  match ← peek with
  | .word "record" => if !shown then fail "expected something else"
                      skip1; items reserved { p with classes := p.classes ++ [← record reserved none] }
  | .word "enum" =>
    skip1
    let x ← own reserved
    let vs ← parts (ident grammar) "}"
    items reserved { p with enums := p.enums ++ [(x, vs)] }
  | .word "sealed" =>
    eatWords ["sealed", "interface"]
    let x ← own reserved
    discard <| typeParams reserved
    eat "{"
    let rec go (cs : List Class) : R (List Class) := do
      if ← isSym "}" then skip1; return cs
      eatWord "record"
      go (cs ++ [← record reserved (some x)])
    let cs ← go []
    items reserved { p with classes := p.classes ++ cs, unions := p.unions ++ [x] }
  | .word "static" =>
    skip1
    if ← isWord "final" then
      eatWords ["final", "BigInteger"]
      return ← items reserved { p with numbers := p.numbers ++ [← number] }
    let (_, t) ← type
    let name ← ident grammar
    let ps ← fields
    items reserved { p with fns := p.fns ++ [⟨⟨name, ps, ← block⟩, t, shown⟩] }
  | .word x =>
    unless !shown && x == p.outer do fail "expected something else"
    skip1; eat "("; eat ")"; eat "{"; eat "}"
    items reserved p
  | _ => fail "expected something else"
partial def imports (acc : List String := []) : R (List String) := do
  unless ← isWord "import" do return acc
  skip1
  let x ← dotted grammar
  unless ["java.math.BigInteger", "leanto.Rt", "java.util.List"].contains x do throw s!"import {x}"
  eat ";"
  imports (x :: acc)
/-- `reserved`: the types that the code uses. -/
def file (reserved : List String) (text : String) : Except String Parts := do
  let toks ← words lang #[] true true 0 (← uncomment [] text.toList)
  -- (a line's end says nothing in Java)
  (do
    eatWord "package"
    let pkg ← dotted grammar
    eat ";"
    let is ← imports
    -- (without it each of these is of the package, or nothing)
    for (x, i) in [("BigInteger", "java.math.BigInteger"), ("Rt", "leanto.Rt"), ("List", "java.util.List")] do
      let used := (toks.toList.zip (toks.toList.drop 1)).any fun (a, b) => b.w == .word x && a.w != .sym "."
      if used && !is.contains i then throw s!"no import {i}"
    eatWords ["public", "final", "class"]
    let x ← own reserved
    eat "{"
    let p ← items reserved { path := pkg ++ "." ++ x, outer := x }
    unless (← peek) == .eof do fail "expected the end"
    return p : R Parts).run' { toks, deep := 1 }
end Read
end Leanto.Backend.Java
