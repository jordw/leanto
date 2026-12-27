import Lean.Data.Json
import Leanto.Backend.Check.Read
/-!
# TypeScript syntax: how a tree is written

`X.text` and `S.lines` write the trees of Check/Read.lean, adding only layout and parentheses. TSRead.lean reads text back, and the
printer (TSPrint.lean) refuses a function whose text does not read as the tree it was written from.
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

/-! ## Names -/

/-- A letter beyond ASCII: Latin, Greek or Chinese. There are others; a file with one is refused, as is `x₁`, which is no name. -/
def isLetter (c : Char) : Bool :=
  let n := c.toNat
  (0xc0 ≤ n && n ≤ 0x24f && n != 0xd7 && n != 0xf7) || (0x388 ≤ n && n ≤ 0x3ff && n != 0x38b && n != 0x38d && n != 0x3a2 && n != 0x3f6) || (0x4e00 ≤ n && n ≤ 0x9fa5)
def inWord (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$' || isLetter c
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
