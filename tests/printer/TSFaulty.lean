import Leanto.Backend.TypeScript.TSFile
/-!
# TypeScript's printer with one fault

`X.text`, `S.lines` (TSSyntax.lean), `TsTy.text` and `TsFile.text` (TSFile.lean) again, with a place for each fault. With no fault it writes
what they write, which TS.lean checks of every tree: the copy can't come to differ from them unnoticed.
-/
namespace PrinterTest.TSFaulty
open Leanto.Backend.TypeScript
open Leanto.Backend.Check.Code (X S)

/-- The operators that the printer is given: any, since it writes all alike. -/
def ops : List String := ["||", "&&", "^", "&", "===", "!==", "<", "<=", ">", ">=", ">>", ">>>", "+", "-", "*", "/", "%"]

/-- The places where `inner`, `head` or `part` may put parentheses. -/
def sites : List String :=
  ["spread", "field", "element", "dots", "member", "index", "callee", "argument", "typeof", "unary", "left", "right", "condition",
   "then", "else", "nonnull", "cast"]

def faults : List String :=
  sites.map ("no parentheses: " ++ ·) ++
  ["no parentheses: a number before . [ (", "no parentheses: a character before . [ (", "no parentheses: an object before . [ (",
   "no parentheses: array of", "no parentheses: in a union", "no parentheses: line of a union",
   "no escape: quote", "no escape: backslash", "no escape: line feed", "no escape: carriage return", "no escape: other controls", "no escape: delete",
   "no escape: beyond ASCII", "swapped: surrogates",
   "escape too short", "no escape: literal type", "no escape: import path", "no escape: end of comment",
   "swapped: operands", "swapped: branches of ?:", "swapped: index", "swapped: arguments", "swapped: elements", "swapped: fields",
   "swapped: branches of if", "swapped: index and value", "swapped: statements", "swapped: labels", "swapped: cases",
   "swapped: union", "swapped: tuple", "swapped: type arguments", "swapped: fields of a type", "swapped: parameters of a function type",
   "swapped: parameters", "swapped: parameter types", "swapped: generics", "swapped: fields of a record", "swapped: items",
   "swapped: imports", "swapped: lines of a doc",
   "no braces: object", "no braces: block", "no braces: if", "no braces: else", "no braces: while (true)", "no braces: while",
   "no braces: case", "no braces: default", "no brace: switch",
   "dropped: cast", "dropped: !", "dropped: bigint suffix", "dropped: case label", "dropped: else", "dropped: argument",
   "dropped: element", "dropped: field", "dropped: statement", "dropped: default", "dropped: readonly array", "dropped: readonly tuple",
   "dropped: readonly field", "dropped: readonly of a record", "dropped: type argument", "dropped: export", "dropped: generics",
   "dropped: result type", "dropped: type parameters", "dropped: doc", "dropped: comment", "dropped: last of a union's lines",
   "open comment", "always shorthand", "line break after return"]

variable (F : String)

def swap {α} (on : Bool) (l : List α) : List α := if on then l.reverse else l
def swap2 {α} (on : Bool) (a b : α) : α × α := if on then (b, a) else (a, b)
def less {α} (on : Bool) (l : List α) : List α := if on then l.dropLast else l

def hex (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
def unit (n : Nat) : String := "\\u" ++ String.ofList [hex (n / 4096), hex (n / 256 % 16), hex (n / 16 % 16), hex (n % 16)]
/-- As `Lean.Json.str` writes it, and what is not of ASCII as its UTF-16 units. -/
def quoteChar (c : Char) : String :=
  let n := c.toNat
  if c == '"' then (if F == "no escape: quote" then "\"" else "\\\"")
  else if c == '\\' then (if F == "no escape: backslash" then "\\" else "\\\\")
  else if c == '\n' then (if F == "no escape: line feed" then "\n" else "\\n")
  else if c == '\r' then (if F == "no escape: carriage return" then "\r" else "\\r")
  else if 0x20 ≤ n && n < 0x7f || n < 0x20 && F == "no escape: other controls" then String.singleton c
  else if n == 0x7f then (if F == "no escape: delete" then String.singleton c else unit n)
  else if 0x7f < n && F == "no escape: beyond ASCII" then String.singleton c
  else if 0x10000 ≤ n then (if F == "swapped: surrogates" then unit (0xDC00 + n % 0x400) ++ unit (0xD7C0 + n / 0x400) else unit (0xD7C0 + n / 0x400) ++ unit (0xDC00 + n % 0x400))
  else if 0x7f < n then unit n
  else if F == "escape too short" then s!"\\u{hex (n / 16)}{hex (n % 16)}" else s!"\\u00{hex (n / 16)}{hex (n % 16)}"
def quoteF (s : String) : String := "\"" ++ String.join (s.toList.map (quoteChar F)) ++ "\""

/-! ## Expressions and statements -/

mutual
partial def text (e : X) : String :=
  match e with
  | .id x | .sym x => x
  | .int n s => s!"{n}{if F == "dropped: bigint suffix" then "" else s}"
  | .chr n => if 32 ≤ n && n < 127 then s!"{n} /* '{Char.ofNat n}' {if F == "open comment" then "" else "*/"}" else toString n
  | .str s => quoteF F s
  | .obj _ fs =>
    let field : String × X → String
      | (_, .dots e) => s!"...{inner "spread" e}"
      | (f, e) => let v := part "field" e; if (e matches .id _ && f == v) || F == "always shorthand" then f else s!"{f}: {v}"
    let body := ", ".intercalate ((less (F == "dropped: field") (swap (F == "swapped: fields") fs)).map field)
    if F == "no braces: object" then body else if fs.isEmpty then "{}" else s!"\{ {body} }"
  | .arr es => s!"[{", ".intercalate ((less (F == "dropped: element") (swap (F == "swapped: elements") es)).map (part "element"))}]"
  | .dots e => s!"...{inner "dots" e}"
  | .mem e f => s!"{head "member" e}.{f}"
  | .idx e i => let (a, b) := swap2 (F == "swapped: index") (head "index" e) (text i); s!"{a}[{b}]"
  | .call f es => s!"{head "callee" f}({", ".intercalate ((less (F == "dropped: argument") (swap (F == "swapped: arguments") es)).map (part "argument"))})"
  | .un "typeof" e => s!"typeof {inner "typeof" e}"
  | .un o e => s!"{o}{inner "unary" e}"
  | .bin o a b => let (l, r) := swap2 (F == "swapped: operands") (inner "left" a) (inner "right" b); s!"{l} {o} {r}"
  | .cond c a b => let (a, b) := swap2 (F == "swapped: branches of ?:") (inner "then" a) (inner "else" b); s!"{inner "condition" c} ? {a} : {b}"
  | .cast "" e => s!"{head "nonnull" e}{if F == "dropped: !" then "" else "!"}"
  | .cast ty e => if F == "dropped: cast" then text e else s!"{inner "cast" e} as {ty}"
  | _ => "?"
partial def inner (site : String) (e : X) : String := if X.closed e || F == "no parentheses: " ++ site then text e else s!"({text e})"
partial def head (site : String) (e : X) : String :=
  let wrap (fault : String) := if F == fault || F == "no parentheses: " ++ site then text e else s!"({text e})"
  match e with
  | .int .. => wrap "no parentheses: a number before . [ ("
  | .chr _ => wrap "no parentheses: a character before . [ ("
  | .obj .. => wrap "no parentheses: an object before . [ ("
  | e => inner site e
partial def part (site : String) (e : X) : String :=
  match e with | .bin "<" _ _ => (if F == "no parentheses: " ++ site then text e else s!"({text e})") | e => text e
end

partial def lines (s : S) : List String :=
  let seq (b : List S) : List String := (less (F == "dropped: statement") (swap (F == "swapped: statements") b)).flatMap lines
  let inner (b : List S) : List String := (seq b).map ("  " ++ ·)
  let x (e : X) : String := text F e
  let opened (fault head : String) : String := if F == fault then head else head ++ " {"
  let closed (fault : String) : List String := if F == fault then [] else ["}"]
  match s with
  | .decl y t none => [s!"{t} {y};"]
  | .decl y t (some e) => [s!"{t} {y} = {x e};"]
  | .set y e => [s!"{y} = {x e};"]
  | .setAt y i e => let (a, b) := swap2 (F == "swapped: index and value") (x i) (x e); [s!"{y}[{a}] = {b};"]
  | .run e => [s!"{x e};"]
  | .ret e => if F == "line break after return" then ["return", s!"{x e};"] else [s!"return {x e};"]
  | .cont => ["continue;"]
  | .brk => ["break;"]
  | .block b => (if F == "no braces: block" then [] else ["{"]) ++ inner b ++ closed "no braces: block"
  | .ifS c a b =>
    let (a, b) := swap2 (F == "swapped: branches of if" && !b.isEmpty) a b
    let mid := if b.isEmpty || F == "dropped: else" then []
      else [(if F == "no braces: if" then "" else "} ") ++ (if F == "no braces: else" then "else" else "else {")] ++ inner b
    let tail := if mid.isEmpty then closed "no braces: if" else closed "no braces: else"
    [opened "no braces: if" s!"if ({x c})"] ++ inner a ++ mid ++ tail
  | .switch k cs d =>
    [opened "no brace: switch" s!"switch ({x k})"] ++
    ((swap (F == "swapped: cases") cs).flatMap fun (ns, _, b) =>
      let ns := swap (F == "swapped: labels") ns
      (if F == "dropped: case label" then [] else ns.dropLast.map fun n => s!"  case {x n}:") ++
      [opened "no braces: case" s!"  case {x (ns.getLastD (.str ""))}:"] ++ (inner b).map ("  " ++ ·) ++ (if F == "no braces: case" then [] else ["  }"])) ++
    (if F == "dropped: default" then [] else
      [opened "no braces: default" "  default:"] ++ (inner (d.getD [])).map ("  " ++ ·) ++ (if F == "no braces: default" then [] else ["  }"])) ++
    closed "no brace: switch"
  | .loop b => [opened "no braces: while (true)" "while (true)"] ++ inner b ++ closed "no braces: while (true)"
  | .whileS c b => [opened "no braces: while" s!"while ({x c})"] ++ inner b ++ closed "no braces: while"
  | .setF .. => ["?"]

/-! ## Types and files -/

partial def ty (t : TsTy) : String :=
  let inner (site : String) (t : TsTy) : String := if t.isAtom || F == "no parentheses: " ++ site then ty t else s!"({ty t})"
  let all (l : List TsTy) : List String := l.map ty
  match t with
  | .name ps as =>
    let as := less (F == "dropped: type argument") (swap (F == "swapped: type arguments") as)
    ".".intercalate ps ++ if as.isEmpty then "" else s!"<{", ".intercalate (all as)}>"
  | .lit s => if F == "no escape: literal type" then "\"" ++ s ++ "\"" else quoteF F s
  | .arr t => s!"{if F == "dropped: readonly array" then "" else "readonly "}{inner "array of" t}[]"
  | .tup ts => s!"{if F == "dropped: readonly tuple" then "" else "readonly "}[{", ".intercalate (all (swap (F == "swapped: tuple") ts))}]"
  | .union ts => " | ".intercalate ((swap (F == "swapped: union") ts).map (inner "in a union"))
  | .obj fs =>
    let ro := if F == "dropped: readonly field" then "" else "readonly "
    if fs.isEmpty then "{}" else s!"\{ {"; ".intercalate ((swap (F == "swapped: fields of a type") fs).map fun (f, t) => s!"{ro}{f}: {ty t}")} }"
  | .fn ps r =>
    let ps := swap (F == "swapped: parameters of a function type") ps
    s!"({", ".intercalate (ps.zipIdx.map fun (p, i) => s!"a{i}: {ty p}")}) => {ty r}"

def doc (ls : List String) : List String :=
  if F == "dropped: doc" then [] else
  match (swap (F == "swapped: lines of a doc") ls).map (fun l => if F == "no escape: end of comment" then l else l.replace "*/" "*\u200b/") with
  | [] => []
  | [l] => [s!"/** {l} */"]
  | ls => ["/**"] ++ ls.map (fun l => if l.isEmpty then " *" else s!" * {l}") ++ [" */"]

def item : Item → List String
  | .comment ls => if F == "dropped: comment" then [] else ls.map ("// " ++ ·)
  | .alias d n ps t =>
    let ps := if F == "dropped: type parameters" then [] else swap (F == "swapped: generics") ps
    let head := s!"export type {ty F (.name [n] (ps.map .simple))} ="
    doc F d ++ match t with
      | .union ts@(.obj _ :: _) =>
        let ts := swap (F == "swapped: union") ts
        let line (t : TsTy) : String := if t.isAtom || F == "no parentheses: line of a union" then ty F t else s!"({ty F t})"
        head :: (ts.dropLast.map fun t => s!"  | {line t}") ++
          (if F == "dropped: last of a union's lines" then [";"] else [s!"  | {line (ts.getLastD default)};"])
      | .obj _ => [head, s!"  | {ty F t};"]
      | t => [s!"{head} {ty F t};"]
  | .record d n ps fs =>
    let ps := if F == "dropped: type parameters" then [] else swap (F == "swapped: generics") ps
    let ro := if F == "dropped: readonly of a record" then "" else "readonly "
    doc F d ++ [s!"export interface {ty F (.name [n] (ps.map .simple))} \{"] ++
      ((swap (F == "swapped: fields of a record") fs).map fun (f, t) => s!"  {ro}{f}: {ty F t};") ++ ["}"]
  | .func d exported gs f ts r =>
    let ps := ((swap (F == "swapped: parameters") f.args).zip (swap (F == "swapped: parameter types") ts)).map fun (x, t) => s!"{x}: {ty F t}"
    let gs := if F == "dropped: generics" then [] else swap (F == "swapped: generics") gs
    let result := if F == "dropped: result type" then "" else s!": {ty F r}"
    doc F d ++ [s!"{if exported && F != "dropped: export" then "export " else ""}function {ty F (.name [f.name] (gs.map .simple))}({", ".intercalate ps}){result} \{"] ++
      (f.body.flatMap (lines F)).map ("  " ++ ·) ++ ["}"]

def file (f : TsFile) : String :=
  let imports := (swap (F == "swapped: imports") f.imports).map fun (g, p) =>
    s!"import * as {g} from {if F == "no escape: import path" then "\"" ++ p ++ "\"" else quoteF F p};"
  "\n".intercalate (["// Generated by leanto. Do not edit."] ++ imports ++ ((swap (F == "swapped: items") f.items).flatMap fun i => "" :: item F i)) ++ "\n"

end PrinterTest.TSFaulty
