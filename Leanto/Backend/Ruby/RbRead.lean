import Leanto.Backend.Check.Read
/-!
# Reading generated Ruby

The Ruby that method bodies are written in (RbPrint.lean), grouped as Ruby groups it (Check/Read.lean).
-/
namespace Leanto.Backend.Ruby
open Leanto.Backend.Check.Read
namespace Read

def lang : Lang where
  syms := ["<=>", "===", "**=", "&&=", "||=", "<<=", ">>=", "...", "**", "&&", "||", "::", "==", "!=", "<=", ">=", ">>", "<<", "=~", "!~", "=>", "->", "&.", "..",
    "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "(", ")", "[", "]", "{", "}", ",", ":", ".", ";", "?", "=", "+", "-", "*", "/", "%", "&", "|", "^", "~", "<", ">", "!"]
  unused := ["<=>", "===", "**=", "&&=", "||=", "<<=", ">>=", "...", "**", "<<", "=~", "!~", "=>", "->", "&.", "..", "+=", "-=", "*=", "/=", "%=", "&=", "|=",
    "^=", ";", "|", "~", "{", "}"]
  escapes := ['{', '#']
  code := true
  ruby := true

def keywords : List String :=
  ["alias", "and", "begin", "break", "case", "class", "def", "defined", "do", "else", "elsif", "end", "ensure", "false", "for", "if", "in", "module", "next",
   "nil", "not", "or", "redo", "rescue", "retry", "return", "self", "super", "then", "true", "undef", "unless", "until", "when", "while", "yield", "it"]

/-- `A::B` -/
partial def const (acc : String) : R String := do
  if ← isSym "::" then
    skip1
    let .word x ← peek | fail "expected a constant"
    unless x.front.isUpper do fail "expected a constant"
    skip1
    const (acc ++ "::" ++ x)
  else return acc

def grammar : Grammar where
  keywords := keywords
  level
    | .sym s => match s with
      | "||" => some (s, 1) | "&&" => some (s, 2) | "==" | "!=" => some (s, 3) | "<" | "<=" | ">" | ">=" => some (s, 4) | "^" => some (s, 5) | "&" => some (s, 6)
      | ">>" => some (s, 7) | "+" | "-" => some (s, 8) | "*" | "/" | "%" => some (s, 9) | _ => none
    | _ => none
  once := [3, 4]
  prefixes | .sym "!" => some ("!", 12) | .sym "-" => some ("-", 12) | _ => none
  more _ _ _ := do
    -- `f -x` could be a call of `f`
    if ["-", "*", "&", "/", "%", "+", "<"].any ((← tok).w == .sym ·) && (← tok).space && !(← tok 1).space then fail "expected a space after an operator"
    return none
  primary self := do
    match ← peek with
    | .int n _ => skip1; return .int n
    | .str s => skip1; return .str s
    | .word "true" => skip1; return .id "true"
    | .word "false" => skip1; return .id "false"
    | .word "nil" => skip1; return .id "nil"
    | .word x =>
      if keywords.contains x then fail "expected a value"
      skip1
      return .id (← if x.front.isUpper then const x else pure x)
    | .sym "(" => match ← parts (self 0) ")" with | [e] => return e | _ => fail "expected one value"
    | .sym "[" => return .arr (← parts (do if ← isSym "*" then skip1; return .dots (← self 0) else self 0) "]")
    | .sym s => if s.length > 1 && s.front == ':' && s != "::" then skip1; return .sym (s.drop 1).toString else fail "expected an expression"
    | _ => fail "expected an expression"
  suffix self a := do
    match ← peek with
    | .sym "." =>
      skip1
      match ← peek with
      | .word "nil?" => skip1; return some (.isNull a)
      | .word "is_a?" =>
        skip1
        let [c] ← parts (self 0) ")" | fail "expected one class"
        let some c := c.path? | fail "expected a class"
        return some (.isA a [c] none)
      | .word "new" =>
        skip1
        let .id c := a | fail "expected a class"
        return some (.new c (← if (← isSym "(") then parts (self 0) ")" else pure []))
      | _ => return some (.mem a (← anyName))
    | .sym "(" =>
      if (← tok).space then fail "expected no space"
      return some (.call a (← parts (do
        if let .word f ← peek then
          if ← isSym ":" 1 then
            skip1; skip1
            -- `f:` alone is the variable of that name
            if (← isSym ",") || (← isSym ")") then return .kw f (.id f) else return .kw f (← self 0)
        self 0) ")"))
    | .sym "[" =>
      if (← tok).space then return none
      match ← parts (self 0) "]" with | [i] => return some (.idx a i) | _ => fail "expected one index"
    | _ => return none
  choice self a := do
    unless ← isSym "?" do return a
    skip1
    let x ← self 0
    eat ":"
    return .cond a x (← self 0)

/-- `s if q`, `s unless q` -/
def guarded (s : S) : R S := do
  if ← isWord "if" then skip1; return .ifS (← expr grammar) [s] []
  if ← isWord "unless" then skip1; return .ifS (← expr grammar) [] [s]
  return s
mutual
partial def block (acc : List S := []) : R (List S) := do
  if ["end", "else", "elsif", "when"].any ((← tok).w == .word ·) || (← tok).w == .eof then return acc.reverse
  line
  block ((← stmt) :: acc)
partial def stmt : R S := do
  match ← peek with
  | .word "return" => skip1; guarded (.ret (← expr grammar))
  | .word "next" => skip1; guarded .cont
  | .word "while" => skip1; eatWord "true"; let b ← block; line; eatWord "end"; return .loop b
  | .word "if" => skip1; ifS
  | .word "case" =>
    skip1
    let e ← expr grammar
    let cs ← cases
    let d ← if (← tok).w == .word "else" then (do line; skip1; block) else pure []
    line; eatWord "end"
    return .switch e cs (some d)
  | .word x =>
    if ← isSym "=" 1 then
      if keywords.contains x || x.front.isUpper then fail "expected a variable"
      skip1; skip1
      return .set x (← expr grammar)
    return .run (← expr grammar)
  | _ => return .run (← expr grammar)
partial def ifS : R S := do
  let q ← expr grammar
  let a ← block
  line
  match ← peek with
  | .word "elsif" => skip1; return .ifS q a [← ifS]
  | .word "else" => skip1; let b ← block; line; eatWord "end"; return .ifS q a b
  | _ => eatWord "end"; return .ifS q a []
partial def cases : R (List (List X × Option String × List S)) := do
  unless (← tok).w == .word "when" do return []
  line; skip1
  let rec labels : R (List X) := do
    let e ← expr grammar
    if ← isSym "," then skip1; return e :: (← labels) else return [e]
  let ls ← labels
  return (ls, none, ← block) :: (← cases)
end

/-- What a method ends with is what it returns. -/
partial def result (b : List S) : List S :=
  match b.reverse with
  | .run e :: r => (S.ret e :: r).reverse
  | .ifS q x y :: r => (S.ifS q (result x) (result y) :: r).reverse
  | .switch e cs d :: r => (S.switch e (cs.map fun (l, y, b) => (l, y, result b)) (d.map result) :: r).reverse
  | _ => b

def fn : R Fun := do
  line
  eatWord "def"
  let name ← ident grammar
  let ps ← if ← isSym "(" then parts (ident grammar) ")" else pure []
  let ps := ps.map (·, "")
  if ← isSym "=" then
    skip1
    let e ← expr grammar
    unless (← tok).w == .eof do fail "expected the end"
    return ⟨name, ps, [.ret e]⟩
  let b ← block
  line; eatWord "end"
  unless (← tok).w == .eof do fail "expected the end"
  return ⟨name, ps, result b⟩
def readFn (text : String) : Except String Fun := run lang fn text
end Read
end Leanto.Backend.Ruby
