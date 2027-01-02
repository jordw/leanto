import Lean.Data.Json
import Leanto.Backend.Check.Code
import Leanto.Backend.Letters
/-!
# TypeScript syntax: how a tree is written

`X.text` and `S.lines` write the trees of Check/Code.lean, adding only layout and parentheses. That TypeScript reads the text as
the tree is for the printer's test to say (tests/printer/TS.lean).
-/
namespace Leanto.Backend.TypeScript
open Leanto.Backend.Check.Code (X S mapX mapS)

/-- An expression is the tree that the other languages have (Check/Code.lean). Of TypeScript, `123n` is `.int 123 "n"`; a number that
stands for a character, which a comment shows, is a `.chr`; `true`, `false` and `null` are `.sym`; `e as T` is `.cast "T" e`, and `e!`,
which is for `tsc` too, `.cast "" e`. In an object, `...e` is a field without a name whose value is `.dots e`. -/
def X.bool (b : Bool) : X := .sym (if b then "true" else "false")

/-- `x.push(e);` A statement is the others' too: a `decl` says whether it is a `const` or a `let`. -/
def pushS (x : String) (e : X) : S := .run (.call (.mem (.id x) "push") [e])

/-- What the engine sees: no types and no comments. -/
def erase : X → X := mapX fun | .chr n => .int n | .cast _ e => e | e => e

/-! ## Writing -/

/-- A letter beyond ASCII: what every language takes, and more of Latin and Greek. There are others; a file with one is refused, as is `x₁`, which is no name. -/
def isLetter (c : Char) : Bool :=
  let n := c.toNat
  letter c || (0xc0 ≤ n && n ≤ 0x24f && n != 0xd7 && n != 0xf7) || (0x388 ≤ n && n ≤ 0x3ff && n != 0x38b && n != 0x38d && n != 0x3a2 && n != 0x3f6)
def inWord (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$' || isLetter c

/-- What is not of ASCII is written as its UTF-16 units. -/
def quote (s : String) : String :=
  let unit (n : Nat) : String := let h := String.ofList (Nat.toDigits 16 n); "\\u" ++ "".pushn '0' (4 - h.length) ++ h
  String.join ((Lean.Json.str s).compress.toList.map fun c =>
    let n := c.toNat
    if n < 127 then c.toString else if n < 0x10000 then unit n else unit (0xD800 + (n - 0x10000) / 0x400) ++ unit (0xDC00 + (n - 0x10000) % 0x400))
#guard quote "é\x7f😀\"" == "\"\\u00e9\\u007f\\ud83d\\ude00\\\"\""

/-- How tightly TypeScript binds an operator, for who reads it: what is written is the same for all. (`^`, `&`, the shifts, `/` and
`%` are only in rt.ts.) -/
def prec : String → Option Nat
  | "||" => some 1 | "&&" => some 2 | "^" => some 3 | "&" => some 4 | "===" | "!==" => some 5
  | "<" | "<=" | ">" | ">=" => some 6 | ">>" | ">>>" => some 7 | "+" | "-" => some 8 | "*" | "/" | "%" => some 9 | _ => none

/-- What nothing beside it can take a part of. -/
def X.closed : X → Bool
  | .id _ | .sym _ | .int .. | .chr _ | .str _ | .arr _ | .obj .. | .mem .. | .idx .. | .call .. | .cast "" _ => true
  | _ => false

mutual
/-- An expression's text, by itself. What is in it is in parentheses, whatever the operators, unless it is closed. -/
partial def X.text (e : X) : String :=
  match e with
  | .id x | .sym x => x
  | .int n s => s!"{n}{s}"
  | .chr n => if 32 ≤ n && n < 127 then s!"{n} /* '{Char.ofNat n}' */" else toString n
  | .str s => quote s
  | .obj _ fs =>
    let field : String × X → String
      | (_, .dots e) => s!"...{X.inner e}"
      -- (`{ true }` is an error)
      | (f, e) => if e matches .id _ && X.text e == f then f else s!"{f}: {X.part e}"
    if fs.isEmpty then "{}" else s!"\{ {", ".intercalate (fs.map field)} }"
  | .arr es => s!"[{", ".intercalate (es.map X.part)}]"
  | .dots e => s!"...{X.inner e}"
  | .mem e f => s!"{X.head e}.{f}"
  | .idx e i => s!"{X.head e}[{X.text i}]"
  | .call f es => s!"{X.head f}({", ".intercalate (es.map X.part)})"
  | .un "typeof" e => s!"typeof {X.inner e}"
  | .un o e => s!"{o}{X.inner e}"
  | .bin o a b => s!"{X.inner a} {o} {X.inner b}"
  | .cond c a b => s!"{X.inner c} ? {X.inner a} : {X.inner b}"
  | .cast "" e => s!"{X.head e}!"
  | .cast ty e => s!"{X.inner e} as {ty}"
  -- (a form that TypeScript hasn't is no text that can be read)
  | _ => "?"
/-- Beside an operator. -/
partial def X.inner (e : X) : String := if X.closed e then X.text e else s!"({X.text e})"
/-- Before `.f`, `[i]` or `(a)`. (`5.f` is no member of 5, and `{` can begin a block.) -/
partial def X.head (e : X) : String := match e with | .int .. | .chr _ | .obj .. => s!"({X.text e})" | e => X.inner e
/-- Between commas. (`f(a < b, c > (d))` is a call of `a<b, c>`.) -/
partial def X.part (e : X) : String := match e with | .bin "<" _ _ => s!"({X.text e})" | e => X.text e
end

/-- Whether TypeScript could end types at a `>` before `e`: a call begins after it, or a word that is an operator too. -/
def X.endsTypes (e : X) : Bool :=
  let t := X.inner e
  t.startsWith "(" || ["as", "satisfies"].contains (t.takeWhile inWord).toString
/-- After a `<`, TypeScript looks for the `>` of a type's arguments before it takes `<` for a comparison, and doesn't mind a parenthesis that is
still open: `a < ((b > (c)) ? d : e)` is an error to it. So no `>` that could be that one is written there: `b > c` is `!(b <= c)`. -/
def unlikeTypes : X → X := mapX fun | .bin ">" a b => if X.endsTypes b then .un "!" (.bin "<=" a b) else .bin ">" a b | e => e
/-- That a `>>` in it could be two such `>`. (Generated code has none, and nothing is written for it.) -/
def shiftTypes (e : X) : Bool :=
  let e' := mapX (fun | .bin o a b => if (o == ">>" || o == ">>>") && X.endsTypes b then .sym "" else .bin o a b | e => e) e
  e' != e
def clear : X → X := mapX fun | .bin "<" a b => .bin "<" a (unlikeTypes b) | e => e

partial def S.lines (s : S) : List String :=
  let inner (b : List S) : List String := (b.flatMap S.lines).map ("  " ++ ·)
  let x : X → String := X.text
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

/-! ## Names -/

/-- `Array<Shop.Rule>`: `ArrayRule` -/
def checkedName (k : String) : String :=
  let parts := (String.ofList (k.toList.map fun c => if inWord c || c == '.' then c else ' ')).splitOn " " |>.filter (!·.isEmpty)
  String.join (parts.map fun p => let p := (p.splitOn ".").getLastD p; String.ofList (match p.toList with | c :: r => c.toUpper :: r | [] => []))
/-- Words that can't name a variable in a module. -/
def reservedWords : List String :=
  ["await", "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do", "else", "enum", "export", "extends",
   "false", "finally", "for", "function", "if", "import", "in", "instanceof", "new", "null", "return", "super", "switch", "this", "throw", "true",
   "try", "typeof", "var", "void", "while", "with", "yield", "let", "static", "implements", "interface", "package", "private", "protected",
   "public", "arguments", "eval"]

end Leanto.Backend.TypeScript
