import Leanto.Backend.Check.Read
/-!
# Reading generated Python

The Python that function bodies are written in (PyPrint.lean), grouped as Python groups it (Check/Read.lean).
-/
namespace Leanto.Backend.Python
open Leanto.Backend.Check.Read
namespace Read

def lang : Lang where
  syms := ["**=", "//=", ">>=", "<<=", "...", "**", "//", ">>", "<<", "==", "!=", "<=", ">=", "->", ":=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "@=",
    "(", ")", "[", "]", "{", "}", ",", ":", ".", ";", "@", "=", "+", "-", "*", "/", "%", "&", "|", "^", "~", "<", ">"]
  unused := ["**=", "//=", ">>=", "<<=", "**", "<<", ":=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "@=", ";", "@", "/", "~", "{", "}"]
  escapes := ['U']

def keywords : List String :=
  ["False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue", "def", "del", "elif", "else", "except", "finally",
   "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while", "with", "yield"]

def builtins : List String := ["int", "bool", "str", "tuple", "list", "dict", "float", "object", "type", "rt"]
def ident' : R String := do match ← peek with | .word x => if keywords.contains x then fail "expected a name" else skip1; return x | _ => fail "expected a name"

/-- `is None`, `in (…)`: a comparison too, which can't follow another. -/
def more (self : Nat → R X) (p : Nat) (a : X) : R (Option X) := do
  if p > 4 then return none
  let alone (x : X) : R (Option X) := do
    if ["==", "!=", "<", "<=", ">", ">="].any ((← peek) == .sym ·) || (← isWord "is") || (← isWord "in") || (← isWord "not") then fail "expected no other comparison"
    return some x
  if ← isWord "is" then
    skip1
    let no ← isWord "not"
    if no then skip1
    eatWord "None"
    alone (if no then .un "!" (.isNull a) else .isNull a)
  else if ← isWord "in" then
    skip1
    let .tup es ← self 5 | fail "expected some names"
    alone (.call (.id "in") (a :: es))
  else return none

def grammar : Grammar where
  keywords := keywords
  level
    | .word "or" => some ("||", 1) | .word "and" => some ("&&", 2)
    | .sym s => match s with
      | "==" | "!=" | "<" | "<=" | ">" | ">=" => some (s, 4) | "^" => some (s, 5) | "&" => some (s, 6) | ">>" => some (s, 7)
      | "+" | "-" => some (s, 8) | "*" | "//" | "%" => some (s, 9) | _ => none
    | _ => none
  once := [4]
  prefixes | .word "not" => some ("!", 4) | .sym "-" => some ("-", 10) | _ => none
  more := more
  primary self := do
    match ← peek with
    | .int n _ =>
      -- `0 <= v <= n`, where nothing else can take a part of it
      if let (.sym "<=", .word v, .sym "<=", .int m _) := (← peek 1, ← peek 2, ← peek 3, ← peek 4) then
        let after ← peek 5
        unless [.sym ")", .sym ",", .sym ":", .word "or", .word "and"].contains after && !keywords.contains v do fail "expected no other comparison"
        for _ in [0:5] do skip1
        return .bin "&&" (.bin "<=" (.int n) (.id v)) (.bin "<=" (.id v) (.int m))
      skip1; return .int n
    | .str s => skip1; return .str s
    | .word "True" => skip1; return .id "True"
    | .word "False" => skip1; return .id "False"
    | .word "None" => skip1; return .id "None"
    | .word "isinstance" =>
      skip1
      let ps ← parts (self 0) ")"
      let [e, c] := ps | fail "expected a value and its classes"
      let cs := match c with | .tup cs => cs | c => [c]
      let names := cs.filterMap X.path?
      -- (`True` is an instance of `int`: of the classes that Python has, only `type` is asked)
      if names.isEmpty || names.length != cs.length || names.any builtins.contains then fail "expected classes"
      return .isA e names none
    | .word "type" =>
      skip1
      let [e] ← parts (self 0) ")" | fail "expected a value"
      eatWord "is"
      let no ← isWord "not"
      if no then skip1
      let c ← self 12
      let some c := c.path? | fail "expected a class"
      return if no then .un "!" (.isA e [c] none) else .isA e [c] none
    | .word "lambda" =>
      skip1
      let v ← ident' ; eat ":"
      return .obj "lambda" [(v, ← self 0)]
    | .word "rt" =>
      skip1; eat "."
      return .id ("rt." ++ (← anyName))
    | .word x => if keywords.contains x then fail "expected a value" else skip1; return .id x
    | .sym "(" =>
      -- `(a)` is `a`, and `(a,)` a tuple
      let (es, comma) ← inside (do
        skip1
        if ← isSym ")" then return ([], true)
        let e ← self 0
        if ← isSym "," then skip1; return (e :: (← between (self 0) ")"), true)
        return ([e], false))
      modify fun s => { s with free := if s.toks[s.at_]!.first then s.at_ else s.free }
      eat ")"
      return match es, comma with | [e], false => e | es, _ => .tup es
    | _ => fail "expected an expression"
  suffix self a := do
    match ← peek with
    | .sym "." => skip1; return some (.mem a (← anyName))
    | .sym "(" =>
      return some (.call a (← parts (self 0) ")"))
    | .sym "[" =>
      let l ← parts (do
        let i ← self 0
        if ← isSym ":" then skip1; return .slice a i (← self 0)
        return .idx a i) "]"
      match l with | [x] => return some x | _ => fail "expected one index"
    | _ => return none
  choice self a := do
    unless ← isWord "if" do return a
    skip1
    let q ← self 1
    eatWord "else"
    return .cond q a (← self 0)

mutual
/-- The statements that start where the next one does. -/
partial def block : R (List S) := do
  let t ← tok
  let rec go (acc : List S) : R (List S) := do
    let u ← tok
    if u.w == .eof || u.col < t.col then return acc.reverse
    if u.col > t.col then fail "expected no more space"
    line
    match ← stmt u.col with | some s => go (s :: acc) | none => go acc
  go []
partial def inner : R (List S) := do
  let outer := (← get).free
  eat ":"
  let t ← tok
  unless t.first && t.w != .eof && t.col > (← get).toks[outer]!.col do fail "expected statements inside"
  block
partial def stmt (col : Nat) : R (Option S) := do
  match ← peek with
  | .word "pass" => skip1; return none
  | .word "return" => skip1; return some (.ret (← expr grammar))
  | .word "continue" => skip1; return some .cont
  | .word "while" => let b ← (do skip1; eatWord "True"; inner); return some (.loop b)
  | .word "if" => return some (← ifS col)
  | .word _ =>
    let x ← ident grammar
    if ← isSym ":" then
      skip1
      let ty ← typeText ["=", "\n"]
      let e ← if ← isSym "=" then (do skip1; return some (← expr grammar)) else pure none
      return some (.decl x ty e)
    eat "="
    return some (.set x (← expr grammar))
  | _ => fail "expected a statement"
partial def ifS (col : Nat) : R S := do
  skip1
  let q ← expr grammar
  let a ← inner
  let t ← tok
  if t.first && t.col == col then
    if t.w == .word "elif" then line; return .ifS q a [← ifS col]
    if t.w == .word "else" then line; skip1; return .ifS q a (← inner)
  return .ifS q a []
end

def fn : R Fun := do
  line
  eatWord "def"
  let name ← ident grammar
  let ps ← parts (do let x ← ident grammar; eat ":"; return (x, ← typeText [",", ")"])) ")"
  eat "->"; discard <| typeText [":"]
  modify fun s => { s with free := 0 }
  let b ← inner
  unless (← tok).w == .eof do fail "expected the end"
  return ⟨name, ps, b⟩
def readFn (text : String) : Except String Fun := run lang fn text
end Read
end Leanto.Backend.Python
