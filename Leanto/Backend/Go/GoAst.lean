/-!
# Go, as a tree, and how it is written

`Item` is what a file of Go has in it: of generated code, and of the runtime (rt/*.go). `Item.lines` writes it. An expression inside of another is
in parentheses unless nothing beside it could take a part of it (`E.closed`), whatever the operators: how tightly they bind is nowhere.

The text is as gofmt has it. For that an expression is told how deep it is (`deep`): gofmt leaves out the spaces around `+` and `*` in one of
several arguments. They mean nothing to Go.
-/
namespace Leanto.Backend.Go.Ast

inductive Ty where
  /-- `p.T[as]` -/
  | app (p : List String) (as : List Ty)
  | ptr (t : Ty)
  | slice (t : Ty)
  | array (n : Nat) (t : Ty)
  /-- `func(ps) rs` -/
  | func (ps rs : List Ty)
  /-- `...T`, of the last parameter -/
  | dots (t : Ty)
  deriving Repr, Inhabited, BEq
@[match_pattern] abbrev Ty.name (x : String) : Ty := .app [x] []

inductive E where
  /-- a variable, or a function with its type arguments; `rt.Cons[T]` -/
  | name (p : List String) (ts : List Ty)
  | int (n : Nat)
  /-- a `rune` -/
  | chr (n : Nat)
  | str (s : String)
  /-- `!` `-` `*` `&` -/
  | un (o : String) (e : E)
  | bin (o : String) (a b : E)
  /-- `dots`: the last argument is `e...` -/
  | call (f : E) (es : List E) (dots : Bool)
  /-- `T(e)` -/
  | conv (t : Ty) (e : E)
  /-- a type, where `make` and `new` want one -/
  | type (t : Ty)
  | mem (e : E) (f : String)
  | idx (e i : E)
  /-- `e[i:j]`, `e[i:j:k]` -/
  | slice (e : E) (i j k : Option E)
  /-- `T{f: e}`; without a name, `T{e}` -/
  | lit (t : Ty) (fs : List (String × E))
  /-- `e.(T)` -/
  | is (e : E) (t : Ty)
  deriving Repr, Inhabited, BEq
@[match_pattern] abbrev E.id (x : String) : E := .name [x] []

inductive S where
  /-- `x, y := e` -/
  | decl (xs : List String) (es : List E)
  /-- `var x, y T`, `var x T = e` -/
  | var (xs : List String) (t : Ty) (e : Option E)
  | set (ls es : List E)
  /-- `l += e`; `o`: `+` -/
  | setOp (o : String) (l e : E)
  /-- `l++`; `o`: `+` -/
  | inc (o : String) (l : E)
  | ret (es : List E)
  | run (e : E)
  | brk | cont
  | block (b : List S)
  /-- `if init; q { a } else { b }` -/
  | ifS (init : Option S) (q : E) (a b : List S)
  | forS (init : Option S) (q : Option E) (post : Option S) (b : List S)
  /-- `for i, x := range e` -/
  | range (i x : String) (e : E) (b : List S)
  | switch (e : Option E) (cs : List (List E × List S)) (d : Option (List S))
  /-- `switch y := e.(type)` -/
  | typeSwitch (y : Option String) (e : E) (cs : List (List Ty × List S)) (d : Option (List S))
  deriving Repr, Inhabited, BEq

structure Field where
  doc : List String := []
  name : String
  type : Ty
  deriving Repr, Inhabited, BEq
structure Fn where
  doc : List String := []
  /-- what it is a method of: the name of it, which can be none, and the type -/
  recv : Option (String × Ty) := none
  name : String
  generics : List String := []
  params : List (String × Ty)
  rets : List Ty
  body : List S
  deriving Repr, Inhabited, BEq
inductive Item where
  | struct (doc : List String) (name : String) (generics : List String) (fs : List Field)
  /-- a type whose values are named constants, each one more than the one before -/
  | enum (doc : List String) (name : String) (cs : List String)
  /-- an interface of one method, whose arguments are of the types that the interface is of -/
  | iface (doc : List String) (name : String) (generics : List String) (method : String)
  | const (doc : List String) (name : String) (e : E)
  | var (doc : List String) (name : String) (t : Ty)
  | fn (f : Fn)
  deriving Repr, Inhabited, BEq

/-! ## Writing -/

def commas (xs : List String) : String := ", ".intercalate xs
def brackets (xs : List String) : String := if xs.isEmpty then "" else s!"[{commas xs}]"
partial def Ty.text : Ty → String
  | .app p as => ".".intercalate p ++ brackets (as.map Ty.text)
  | .ptr t => "*" ++ t.text
  | .slice t => "[]" ++ t.text
  | .array n t => s!"[{n}]{t.text}"
  | .func ps rs => s!"func({commas (ps.map Ty.text)}){given rs}"
  | .dots t => "..." ++ t.text
where
  /-- What a function returns, after its parameters. (A function that a function returns is as it is: nothing is after it.) -/
  given (rs : List Ty) : String := match rs with | [] => "" | [t] => " " ++ t.text | ts => s!" ({commas (ts.map Ty.text)})"

/-- Whether it ends in a `func` that returns nothing: a `(` after it would begin its result. -/
def Ty.open : Ty → Bool
  | .ptr t | .slice t | .array _ t | .dots t => t.open
  | .func _ [] => true
  | .func _ [t] => t.open
  | _ => false

/-- A character of a literal: as it is from a space to `~`, and else by its number. -/
def charText (quote c : Char) : String :=
  let n := c.toNat
  let hex : String := let d := String.ofList (Nat.toDigits 16 n); "".pushn '0' (8 - d.length) ++ d
  if c == quote || c == '\\' then "\\" ++ c.toString else if c == '\n' then "\\n" else if c == '\t' then "\\t"
  else if 32 ≤ n && n < 127 then c.toString else "\\U" ++ hex
def strText (s : String) : String := "\"" ++ String.join (s.toList.map (charText '"')) ++ "\""

/-- The operators that gofmt leaves no spaces around where an expression is one of several. -/
def tight (o : String) : Bool := ["+", "-", "|", "^", "*", "/", "%", "<<", ">>", "&", "&^"].contains o
/-- Whether nothing beside `e` can take a part of it. (A `{` before a block begins the block.) -/
def E.closed : E → Bool
  | .un .. | .bin .. | .lit .. => false
  | _ => true

mutual
partial def E.text (deep : Nat := 1) (e : E) : String :=
  match e with
  | .name p ts => ".".intercalate p ++ brackets (ts.map Ty.text)
  | .int n => toString n
  | .chr n => s!"'{charText '\'' (Char.ofNat n)}'"
  | .str s => strText s
  | .un o e => o ++ (if e matches .lit .. then e.text deep else e.inner (if o == "*" then 1 else deep))
  | .bin o a b =>
    let o := if deep > 1 && tight o then o else s!" {o} "
    a.inner (deep + 1) ++ o ++ b.inner (deep + 1)
  | .call f es dots =>
    let deep := if es.length > 1 then deep + 1 else deep
    let args := es.map (E.text deep)
    let args := match dots, args.getLast? with | true, some a => args.dropLast ++ [beforeDots a] | _, _ => args
    s!"{f.head deep}({commas args}{if dots then "..." else ""})"
  | .conv t e => (if (t matches .app .. | .slice _) && !t.open then t.text else s!"({t.text})") ++ s!"({e.text deep})"
  | .type t => t.text
  | .mem e f => s!"{e.head deep}.{f}"
  | .idx e i => s!"{e.head 1}[{i.text (deep + 1)}]"
  | .slice e i j k =>
    let at_ : Option E → String := fun | some e => e.inner (deep + 1) | none => ""
    s!"{e.head 1}[{at_ i}:{at_ j}{match k with | some k => ":" ++ at_ (some k) | none => ""}]"
  | .lit t fs => s!"{t.text}\{{commas (fs.map fun (f, e) => if f.isEmpty then e.text else s!"{f}: {e.text}")}}"
  | .is e t => s!"{e.head deep}.({t.text})"
/-- The last argument before `...`: `5...` begins with the number `5.`. -/
partial def beforeDots (a : String) : String :=
  if (a.toList.reverse.takeWhile fun c => c.isAlphanum || c == '_').getLast?.any Char.isDigit then s!"({a})" else a
/-- Beside an operator. -/
partial def E.inner (deep : Nat) (e : E) : String := if e.closed then e.text deep else s!"({e.text (if deep > 1 then deep - 1 else 1)})"
/-- Before `.f`, `[i]` or `(a)`: `5.f` is no field of 5. -/
partial def E.head (deep : Nat) (e : E) : String := match e with | .int n => s!"({n})" | e => e.inner deep
end

def inner (b : List String) : List String := b.map fun l => if l.isEmpty then l else "\t" ++ l
/-- An expression, before a block or else. Before a block, the `{` of a literal would be taken for the block's. -/
def E.at (header : Bool) (deep : Nat := 1) (e : E) : String :=
  if header && e matches .lit .. | .un _ (.lit ..) then s!"({e.text deep})" else e.text deep
/-- What is on one line: before a `;`, or by itself. `header`: a block comes after it. -/
def S.short (header : Bool := false) : S → String
  | .decl xs es => s!"{commas xs} := {commas (es.map (E.at header (if xs.length > 1 && es.length > 1 then 2 else 1)))}"
  | .var xs t e => s!"var {commas xs} {t.text}{match e with | some e => " = " ++ e.at header | none => ""}"
  | .set ls es => let d := if ls.length > 1 && es.length > 1 then 2 else 1; s!"{commas (ls.map (E.at header d))} = {commas (es.map (E.at header d))}"
  | .setOp o l e => s!"{l.at header} {o}= {e.at header}"
  | .inc o l => s!"{l.at header 2}{o}{o}"
  | .ret [] => "return"
  | .ret es => s!"return {commas (es.map (E.at header))}"
  | .run e => e.at header
  | .brk => "break"
  | .cont => "continue"
  | _ => "?"
partial def S.lines (s : S) : List String :=
  let body (b : List S) : List String := inner (b.flatMap S.lines)
  let before (init : Option S) : String := match init with | some s => s.short true ++ "; " | none => ""
  let cases (head : String) (cs : List (String × List S)) (d : Option (List S)) : List String :=
    [s!"switch {head}\{"] ++ cs.flatMap (fun (l, b) => s!"case {l}:" :: body b) ++ (match d with | some d => "default:" :: body d | none => []) ++ ["}"]
  match s with
  | .block b => ["{"] ++ body b ++ ["}"]
  | .ifS init q a b =>
    [s!"if {before init}{q.at true} \{"] ++ body a ++ match b with
      | [] => ["}"]
      | [s@(.ifS ..)] => match s.lines with | l :: ls => ("} else " ++ l) :: ls | [] => []
      | b => ["} else {"] ++ body b ++ ["}"]
  | .forS none q none b => [s!"for {match q with | some q => q.at true ++ " " | none => ""}\{"] ++ body b ++ ["}"]
  | .forS init q post b =>
    [s!"for {match init with | some s => s.short true | none => ""}; {(q.map (E.at true)).getD ""}; {match post with | some s => s.short true ++ " " | none => ""}\{"] ++ body b ++ ["}"]
  | .range i x e b => [s!"for {if x.isEmpty then i else s!"{i}, {x}"} := range {e.at true} \{"] ++ body b ++ ["}"]
  | .switch e cs d => cases (match e with | some e => e.at true ++ " " | none => "") (cs.map fun (es, b) => (commas (es.map E.text), b)) d
  | .typeSwitch y e cs d => cases (s!"{match y with | some y => y ++ " := " | none => ""}{e.head 1}.(type) ") (cs.map fun (ts, b) => (commas (ts.map Ty.text), b)) d
  | s => [s.short]

/-- Other indented lines of a doc comment as gofmt writes them: a tab before each, and an empty line around them. (`lists` is after it.) -/
def indented (ls : List String) : List String :=
  let inner (l : String) : Bool := l.startsWith " "
  let rec go (fuel : Nat) (before : List String) (ls : List String) : List String := match fuel, ls with
    | 0, _ | _, [] => before.reverse ++ ls
    | fuel + 1, l :: rest =>
      let list := (before.head?.map fun b => b.startsWith "- " || b.startsWith "* " || b.startsWith "+ " || b.startsWith "  ").getD false
      if !inner l || list then go fuel (l :: before) rest else
        let run := ls.takeWhile inner; let rest := ls.drop run.length
        let n := (run.map fun l => (l.toList.takeWhile (· == ' ')).length).foldl min 1000
        let before := if (before.head?.getD "").isEmpty then before else "" :: before
        let out := run.map fun l => "\t" ++ String.ofList (l.toList.drop n)
        go fuel ((if (rest.head?.getD "").isEmpty then [] else [""]) ++ out.reverse ++ before) rest
  go (ls.length + 1) [] ls
/-- A doc comment's bulleted lists as gofmt writes them: `  - item`, its next lines under the item's text. -/
def lists (ls : List String) : List String :=
  let bullet (l : String) : Bool := l.startsWith "* " || l.startsWith "- " || l.startsWith "+ "
  (ls.foldl (fun (acc, inList) l =>
    if bullet l then (acc.push ("  - " ++ (String.ofList ((l.toList.drop 2).dropWhile (· == ' ')))), true)
    else if inList && l.startsWith " " then (acc.push ("    " ++ String.ofList (l.toList.dropWhile (· == ' '))), true)
    else (acc.push l, false)) (#[], false)).1.toList
/-- A comment before a declaration. -/
def docs (ls : List String) : List String := (lists (indented ls)).map fun l => if l.isEmpty then "//" else if l.startsWith "\t" then "//" ++ l else s!"// {l}"

/-- The fields of a struct, their types below each other from one comment to the next. -/
def fields (fs : List Field) : List String :=
  let rec go : List Field → List (List Field)
    | [] => []
    | f :: fs => match go fs with
      | (g :: gs) :: r => if g.doc.isEmpty then (f :: g :: gs) :: r else [f] :: (g :: gs) :: r
      | r => [f] :: r
  (go fs).flatMap fun run =>
    let n := (run.map (·.name.length)).foldl max 0
    run.flatMap fun f => docs f.doc ++ [s!"{f.name}{"".pushn ' ' (n + 1 - f.name.length)}{f.type.text}"]
/-- `[A, B any]` -/
def anyOf (gs : List String) : String := if gs.isEmpty then "" else s!"[{commas gs} any]"
def paramText (p : String × Ty) : String := if p.1.isEmpty then p.2.text else s!"{p.1} {p.2.text}"
def Fn.lines (f : Fn) : List String :=
  let recv := match f.recv with | some p => s!"({paramText p}) " | none => ""
  let head := s!"func {recv}{f.name}{anyOf f.generics}({commas (f.params.map paramText)}){Ty.text.given f.rets} \{"
  docs f.doc ++ if f.body.isEmpty then [head ++ "}"] else [head] ++ inner (f.body.flatMap S.lines) ++ ["}"]
/-- What the constants are numbers of. -/
def enumType (cs : List String) : String := if cs.length ≤ 256 then "uint8" else "uint16"
def Item.lines : Item → List String
  | .struct d n gs fs => docs d ++ if fs.isEmpty then [s!"type {n}{anyOf gs} struct\{}"] else [s!"type {n}{anyOf gs} struct \{"] ++ inner (fields fs) ++ ["}"]
  | .enum d n cs => docs d ++ [s!"type {n} {enumType cs}", "", "const ("] ++ inner (match cs with | c :: cs => s!"{c} {n} = iota" :: cs | [] => []) ++ [")"]
  | .iface d n gs m => docs d ++ [s!"type {n}{anyOf gs} interface\{ {m}({commas gs}) }"]
  | .const d n e => docs d ++ [s!"const {n} = {e.text}"]
  | .var d n t => docs d ++ [s!"var {n} {t.text}"]
  | .fn f => f.lines
/-- `imports`: the name that the file has for a package, or none, and the package. -/
def file (top : List String) (package : String) (imports : List (String × String)) (items : List Item) : String :=
  let imps := imports.map fun (a, p) => s!"import {if a.isEmpty then "" else a ++ " "}{strText p}"
  "\n".intercalate (top ++ [s!"package {package}"] ++ (if imps.isEmpty then [] else "" :: imps) ++ items.flatMap (fun i => "" :: i.lines) ++ [""])

end Leanto.Backend.Go.Ast
