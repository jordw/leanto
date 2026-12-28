import Leanto.Backend.Check.Read
import Leanto.Backend.Dyn.Model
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

/-- `(a, b)`, which is due. -/
def among {α} (p : R α) : R (List α) := do
  unless ← isSym "(" do fail "expected ("
  parts p ")"
/-- `is None`, `in (…)`: a comparison too, which can't follow another; but for `0 <= e <= n`, both of which are asked. -/
def more (self : Nat → R X) (p : Nat) (a : X) : R (Option X) := do
  if p > 4 then return none
  let alone (x : X) : R (Option X) := do
    if ["==", "!=", "<", "<=", ">", ">="].any ((← peek) == .sym ·) || (← isWord "is") || (← isWord "in") || (← isWord "not") then fail "expected no other comparison"
    return some x
  if let .int .. := a then if ← isSym "<=" then
    let start ← get
    skip1
    let e ← self 5
    if ← isSym "<=" then
      skip1
      let .int m _ ← self 5 | fail "expected a number"
      return ← alone (.bin "&&" (.bin "<=" a e) (.bin "<=" e (.int m)))
    set start
  if ← isWord "is" then
    skip1
    let no ← isWord "not"
    if no then skip1
    -- `type(e) is C`
    let e ← (match a with
      | .call (.id "type") [e] => do
        match (← self 5).path? with | some c => return X.isA e [c] none | none => fail "expected a class"
      | a => do if (← self 5) == .id "None" then return X.isNull a else fail "expected None" : R X)
    alone (if no then .un "!" e else e)
  else
  let no ← isWord "not"
  if (← isWord "in") || (no && (← isWord "in" 1)) then
    skip1
    if no then skip1
    let .tup es ← self 5 | fail "expected some names"
    let e := .call (.id "in") (a :: es)
    alone (if no then .un "!" e else e)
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
  onceToo w := [.word "is", .word "in", .word "not"].contains w
  prefixes | .word "not" => some ("!", 4) | .sym "-" => some ("-", 10) | _ => none
  more := more
  primary self := do
    match ← peek with
    | .int n _ => skip1; return .int n
    | .str s => skip1; return .str s
    | .word "True" => skip1; return .id "True"
    | .word "False" => skip1; return .id "False"
    | .word "None" => skip1; return .id "None"
    | .word "isinstance" =>
      skip1
      let ps ← among (self 0)
      let [e, c] := ps | fail "expected a value and its classes"
      let cs := match c with | .tup cs => cs | c => [c]
      let names := cs.filterMap X.path?
      -- (`True` is an instance of `int`: of the classes that Python has, only `type` is asked)
      if names.isEmpty || names.length != cs.length || names.any builtins.contains then fail "expected classes"
      return .isA e names none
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
      modify fun s => { s with free := if ((s.toks[s.at_]?.map (·.first)).getD true) then s.at_ else s.free }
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

/-- A type, as text without spaces: names, `C[A, B]`, `A | B`, and in brackets `...`, strings and lists of types. -/
partial def type (args : Bool := false) : R String := do
  let one ← match ← peek with
    | .word "None" => skip1; pure "None"
    | .word _ => do
      let x ← dotted grammar
      if ← isSym "[" then
        let ps ← parts (type true) "]"
        if ps.isEmpty then fail "expected a type"
        -- (`C[A,]` is `C` of a tuple)
        let s ← get
        if ps.length == 1 && (s.toks[s.at_ - 2]?.map (·.w)) == some (.sym ",") then fail "expected a type"
        pure s!"{x}[{",".intercalate ps}]"
      else pure x
    | .sym "..." => if args then skip1; return "..." else fail "expected a type"
    | .str s => if args then skip1; return s.quote else fail "expected a type"
    | .sym "[" => if args then return s!"[{",".intercalate (← parts (type true) "]")}]" else fail "expected a type"
    | _ => fail "expected a type"
  if ← isSym "|" then skip1; return one ++ "|" ++ (← type)
  return one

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
  unless t.first && t.w != .eof && t.col > (((← get).toks[outer]?.map (·.col)).getD 0) do fail "expected statements inside"
  block
partial def stmt (col : Nat) : R (Option S) := do
  match ← peek with
  | .word "pass" => skip1; return none
  | .word "return" => skip1; return some (.ret (← expr grammar))
  | .word "continue" => skip1; return some .cont
  -- (a word that no function has)
  | .word "raise" => skip1; return some (.run (.call (.id "raise") [← expr grammar]))
  | .word "while" => let b ← (do skip1; eatWord "True"; inner); return some (.loop b)
  | .word "if" => return some (← ifS col)
  | .word _ =>
    let x ← ident grammar
    if ← isSym ":" then
      skip1
      let ty ← type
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

/-- The names that statements give a value, and those that they only annotate. -/
partial def namesIn (ss : List S) : List String × List String := ss.foldl (init := ([], [])) fun (a, b) s =>
  let (c, d) := match s with
    | .set x _ | .decl x _ (some _) => ([x], [])
    | .decl x _ none => ([], [x])
    | .loop b => namesIn b
    | .ifS _ t e => let (c, d) := namesIn t; let (c', d') := namesIn e; (c ++ c', d ++ d')
    | _ => ([], [])
  (a ++ c, b ++ d)
/-- Without the annotations that have no value. -/
partial def runs (ss : List S) : List S := ss.filterMap fun
  | .decl _ _ none => none
  | .loop b => some (.loop (runs b))
  | .ifS q a b => some (.ifS q (runs a) (runs b))
  | s => some s

def fn : R Fun := do
  line
  eatWord "def"
  let name ← ident grammar
  let ps ← among (do let x ← ident grammar; eat ":"; return (x, ← type))
  eat "->"; discard type
  modify fun s => { s with free := 0 }
  let b ← inner
  unless (← tok).w == .eof do fail "expected the end"
  -- an annotation without a value does nothing when the function runs. It makes the name a variable of the function's, which one that has a
  -- value somewhere is anyway
  let (given, noted) := namesIn b
  if let some x := noted.find? fun x => !given.contains x then throw s!"expected a value for {x} somewhere"
  if noted.eraseDups.length != noted.length || noted.any (ps.map (·.1)).contains then throw "expected each name to be annotated once"
  return ⟨name, ps, runs b⟩
/-- `type T[A] = …`: its name. -/
def alias : R String := do
  line
  eatWord "type"
  let name ← ident grammar
  if ← isSym "[" then discard <| parts (ident grammar) "]"
  eat "="; discard type
  unless (← tok).w == .eof do fail "expected the end"
  return name
/-- A class with fields, and the checks of what they are made with. -/
def cls : R Dyn.Cls := do
  line
  eatWord "class"
  let name ← ident grammar
  if ← isSym "[" then discard <| parts (ident grammar) "]"
  eat ":"
  let t ← tok
  unless t.first && t.col > 0 do fail "expected the class's fields"
  let mut fields : List String := []
  let mut checks : List S := []
  let mut on := true
  while on do
    let u ← tok
    if u.w == .eof then on := false
    else
      if u.col != t.col then fail "expected another field"
      line
      if u.w == .word "pass" then skip1
      else if u.w == .word "def" then
        for w in ["def", "__post_init__"] do eatWord w
        eat "("; eatWord "self"; eat ")"; eat "->"; eatWord "None"
        checks ← inner
        unless (← tok).w == .eof do fail "expected the class's end"
      else
        let f ← ident grammar
        eat ":"; discard type
        unless (← tok).first || (← tok).w == .eof do fail "expected the end of the field"
        fields := fields ++ [f]
  return { name, params := fields, inits := fields.map fun f => (f, .id f), checks }
def readFn (text : String) : Except String Fun := run lang fn text
end Read
end Leanto.Backend.Python
