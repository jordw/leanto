import Leanto.Backend.TypeScript.TSSyntax
/-!
# TypeScript's printer with one fault

`X.text` and `S.lines` (Leanto/Backend/TypeScript/TSSyntax.lean) again, with a place for each fault. With no fault it writes what they
write, which TS.lean checks of every tree: the copy can't come to differ from them unnoticed.
-/
namespace PrinterTest.TSFaulty
open Leanto.Backend.TypeScript
open Leanto.Backend.Check.Read (X S)

def ops : List String := ["||", "&&", "^", "&", "===", "!==", "<", "<=", ">", ">=", ">>", ">>>", "+", "-", "*", "/", "%"]

/-- The places where parentheses are put. -/
def sites : List String := ["spread", "member", "index", "callee", "typeof", "not", "neg", "left", "right", "condition", "nonnull", "cast"]

def faults : List String :=
  sites.map ("no parentheses: " ++ ·) ++ ops.map ("precedence one higher: " ++ ·) ++ ops.map ("precedence one lower: " ++ ·) ++
  ["no escape: quote", "no escape: backslash", "no escape: line feed", "no escape: carriage return", "no escape: other controls",
   "escape too short", "swapped: operands", "swapped: branches of ?:", "swapped: index", "swapped: arguments", "swapped: elements",
   "swapped: fields", "swapped: branches of if", "swapped: index and value", "swapped: statements", "swapped: labels", "swapped: cases",
   "no braces: object", "no braces: block", "no braces: if", "no braces: else", "no braces: while (true)", "no braces: while", "no braces: case",
   "no braces: default", "no brace: switch", "dropped: cast", "dropped: !", "dropped: bigint suffix", "dropped: case label",
   "dropped: else", "open comment", "always shorthand", "line break after return"]

variable (F : String)

def hex (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
/-- As `Lean.Json.str` writes it. -/
def quoteChar (c : Char) : String :=
  let n := c.toNat
  if c == '"' then (if F == "no escape: quote" then "\"" else "\\\"")
  else if c == '\\' then (if F == "no escape: backslash" then "\\" else "\\\\")
  else if c == '\n' then (if F == "no escape: line feed" then "\n" else "\\n")
  else if c == '\r' then (if F == "no escape: carriage return" then "\r" else "\\r")
  else if 0x20 ≤ n || F == "no escape: other controls" then String.singleton c
  else if F == "escape too short" then s!"\\u{hex (n / 16)}{hex (n % 16)}" else s!"\\u00{hex (n / 16)}{hex (n % 16)}"
def quoteF (s : String) : String := "\"" ++ String.join (s.toList.map (quoteChar F)) ++ "\""

def swap {α} (on : Bool) (l : List α) : List α := if on then l.reverse else l
def swap2 {α} (on : Bool) (a b : α) : α × α := if on then (b, a) else (a, b)
def precF (o : String) : Nat :=
  let p := (prec o).getD 0
  if F == "precedence one higher: " ++ o then p + 1 else if F == "precedence one lower: " ++ o then p - 1 else p
def parenF (site : String) (want : Nat) (x : String × Nat) : String := if F == "no parentheses: " ++ site then x.1 else paren want x

partial def text (e : X) : String × Nat :=
  let on (site : String) (p : Nat) (e : X) : String := parenF F site p (text e)
  let args (es : List X) : String := ", ".intercalate (es.map fun e => (text e).1)
  match e with
  | .id x | .sym x => (x, 11)
  | .int n s => (s!"{n}{if F == "dropped: bigint suffix" then "" else s}", 11)
  | .chr n => (if 32 ≤ n && n < 127 then s!"{n} /* '{Char.ofNat n}' {if F == "open comment" then "" else "*/"}" else toString n, 11)
  | .str s => (quoteF F s, 11)
  | .obj _ fs =>
    let field : String × X → String
      | (_, .dots e) => s!"...{on "spread" 11 e}"
      | (f, e) => let v := (text e).1; if f == v || F == "always shorthand" then f else s!"{f}: {v}"
    let body := ", ".intercalate ((swap (F == "swapped: fields") fs).map field)
    (if F == "no braces: object" then body else if fs.isEmpty then "{}" else s!"\{ {body} }", 11)
  | .arr es => (s!"[{args (swap (F == "swapped: elements") es)}]", 11)
  | .dots e => (s!"...{(text e).1}", 0)
  | .mem e f => (s!"{on "member" 11 e}.{f}", 11)
  | .idx e i => let (a, b) := swap2 (F == "swapped: index") (on "index" 11 e) (text i).1; (s!"{a}[{b}]", 11)
  | .call f es => (s!"{on "callee" 11 f}({args (swap (F == "swapped: arguments") es)})", 11)
  | .un "typeof" e => (s!"typeof {on "typeof" 10 e}", 10)
  | .un "!" e => (s!"!{on "not" 10 e}", 10)
  | .un o e => (s!"{o}{on "neg" 11 e}", 10)
  | .bin o a b =>
    let p := precF F o
    let (l, r) := swap2 (F == "swapped: operands") (on "left" p a) (on "right" (p + 1) b)
    (s!"{l} {o} {r}", p)
  | .cond c a b =>
    let (a, b) := swap2 (F == "swapped: branches of ?:") (text a).1 (text b).1
    (s!"{on "condition" 1 c} ? {a} : {b}", 0)
  | .cast "" e => (s!"{on "nonnull" 11 e}{if F == "dropped: !" then "" else "!"}", 11)
  | .cast ty e => if F == "dropped: cast" then text e else (s!"{on "cast" 6 e} as {ty}", 6)
  | _ => ("?", 11)

partial def lines (s : S) : List String :=
  let seq (b : List S) : List String := (swap (F == "swapped: statements") b).flatMap lines
  let inner (b : List S) : List String := (seq b).map ("  " ++ ·)
  let x (e : X) : String := (text F e).1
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
    [opened "no braces: default" "  default:"] ++ (inner (d.getD [])).map ("  " ++ ·) ++ (if F == "no braces: default" then [] else ["  }"]) ++ closed "no brace: switch"
  | .loop b => [opened "no braces: while (true)" "while (true)"] ++ inner b ++ closed "no braces: while (true)"
  | .whileS c b => [opened "no braces: while" s!"while ({x c})"] ++ inner b ++ closed "no braces: while"
  | .setF .. => ["?"]

end PrinterTest.TSFaulty
