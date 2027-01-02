import Leanto.Backend.Go.GoAst
/-!
# Go's printer with one fault

The writing of GoAst.lean again, with a place for each fault. With no fault it writes what that writes, which Go.lean checks of every tree:
the copy can't come to differ from it unnoticed.
-/
namespace PrinterTest.GoFaulty
open Leanto.Backend.Go.Ast

class Fault where
  name : String
variable [Fault]
def F : String := Fault.name

def commas (xs : List String) : String := ", ".intercalate xs
def brackets (xs : List String) : String := if xs.isEmpty then "" else s!"[{commas xs}]"
partial def tyText : Ty → String
  | .app p as => ".".intercalate p ++ (if F == "dropped: type arguments of a type" then "" else brackets (as.map tyText))
  | .ptr t => (if F == "dropped: a pointer" then tyText t else "*" ++ tyText t)
  | .slice t => (if F == "dropped: a slice" then tyText t else "[]" ++ tyText t)
  | .array n t => (if F == "dropped: an array's length" then s!"[]{tyText t}" else s!"[{n}]{tyText t}")
  | .func ps rs => s!"func({commas ((if F == "swapped: parameters of a func" then ps.reverse.map tyText else ps.map tyText))}){given rs}"
  | .dots t => (if F == "dropped: dots of a type" then tyText t else "..." ++ tyText t)
where
  /-- What a function returns, after its parameters. (A function that a function returns is as it is: nothing is after it.) -/
  given (rs : List Ty) : String := match rs with | [] => "" | [t] => " " ++ tyText t | ts => (if F == "no parentheses: several results" then s!" {commas (ts.map tyText)}" else s!" ({commas (ts.map tyText)})")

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
  if (c == quote && F != "escape: quote") || (c == '\\' && F != "escape: backslash") then "\\" ++ c.toString else if c == '\n' then (if F == "escape: newline" then c.toString else "\\n") else if c == '\t' then (if F == "escape: tab" then "t" else "\\t")
  else if 32 ≤ n && (if F == "escape: delete" then n < 128 else n < 127) then c.toString else (if F == "escape: beyond ASCII" then c.toString else "\\U" ++ hex)
def strText (s : String) : String := "\"" ++ String.join (s.toList.map (charText '"')) ++ "\""

/-- The operators that gofmt leaves no spaces around where an expression is one of several. -/
def tight (o : String) : Bool := ["+", "-", "|", "^", "*", "/", "%", "<<", ">>", "&", "&^"].contains o
/-- Whether nothing beside `e` can take a part of it. (A `{` before a block begins the block.) -/
def E.closed : E → Bool
  | .un .. | .bin .. | .lit .. => false
  | _ => true

mutual
partial def eText (e : E) (deep : Nat := 1) : String :=
  match e with
  | .name p ts => ".".intercalate p ++ (if F == "dropped: type arguments" then "" else brackets (ts.map tyText))
  | .int n => toString n
  | .chr n => s!"'{charText '\'' (Char.ofNat n)}'"
  | .str s => strText s
  | .un o e => (if F == "dropped: an operator" then "" else o) ++ (if e matches .lit .. then eText e deep else eInner e (if o == "*" then 1 else deep))
  | .bin o a b =>
    let o := if deep > 1 && tight o then o else s!" {o} "
    (if F == "swapped: operands" then eInner b (deep + 1) ++ o ++ eInner a (deep + 1) else eInner a (deep + 1) ++ o ++ eInner b (deep + 1))
  | .call f es dots =>
    let deep := if es.length > 1 then deep + 1 else deep
    let args := (if F == "swapped: arguments" then es.reverse.map (eText · deep) else es.map (eText · deep))
    let args := match dots, args.getLast? with | true, some a => args.dropLast ++ [beforeDots a] | _, _ => args
    s!"{eHead f deep}({commas args}{(if F == "dropped: dots" then "" else if dots then "..." else "")})"
  | .conv t e => (if (t matches .app .. | .slice _) && (if F == "no parentheses: a conversion to a slice of funcs" then true else !t.open) then tyText t else (if F == "no parentheses: a conversion's type" then tyText t else s!"({tyText t})")) ++ s!"({eText e deep})"
  | .type t => tyText t
  | .mem e f => s!"{eHead e deep}.{f}"
  | .idx e i => (if F == "swapped: index and indexed" then s!"{eHead i 1}[{eText e (deep + 1)}]" else s!"{eHead e 1}[{eText i (deep + 1)}]")
  | .slice e i j k =>
    let at_ : Option E → String := fun | some e => eInner e (deep + 1) | none => ""
    s!"{eHead e 1}[{at_ (if F == "swapped: bounds of a slice" then j else i)}:{at_ (if F == "swapped: bounds of a slice" then i else j)}{match k with | some k => (if F == "dropped: a slice's third" then "" else ":" ++ at_ (some k)) | none => ""}]"
  | .lit t fs => s!"{tyText t}\{{commas ((if F == "swapped: fields of a literal" then fs.reverse else fs).map fun (f, e) => if f.isEmpty then eText e else (if F == "dropped: a literal's key" then eText e else s!"{f}: {eText e}"))}}"
  | .is e t => (if F == "dropped: an asserted type" then s!"{eHead e deep}.(type)" else s!"{eHead e deep}.({tyText t})")
/-- The last argument before `...`: `5...` begins with the number `5.`. -/
partial def beforeDots (a : String) : String :=
  if (a.toList.reverse.takeWhile fun c => c.isAlphanum || c == '_').getLast?.any Char.isDigit then (if F == "no parentheses: a number before dots" then a else s!"({a})") else a
/-- Beside an operator. -/
partial def eInner (e : E) (deep : Nat) : String := if e.closed then eText e deep else (if F == "no parentheses: an operand" then eText e deep else s!"({eText e (if deep > 1 then deep - 1 else 1)})")
/-- Before `.f`, `[i]` or `(a)`: `5.f` is no field of 5. -/
partial def eHead (e : E) (deep : Nat) : String := match e with | .int n => (if F == "no parentheses: a number before a dot" then toString n else s!"({n})") | e => eInner e deep
end

def inner (b : List String) : List String := b.map fun l => if l.isEmpty then l else "\t" ++ l
/-- An expression, before a block or else. Before a block, the `{` of a literal would be taken for the block's. -/
def eAt (e : E) (header : Bool) (deep : Nat := 1) : String :=
  if header && !(F == "no parentheses: a literal before a block") && e matches .lit .. | .un _ (.lit ..) then s!"({eText e deep})" else eText e deep
/-- What is on one line: before a `;`, or by itself. `header`: a block comes after it. -/
def sShort (s : S) (header : Bool := false) : String := match s with
  | .decl xs es => s!"{commas (if F == "swapped: declared names" then xs.reverse else xs)} := {commas (es.map (E.at header (if xs.length > 1 && es.length > 1 then 2 else 1)))}"
  | .var xs t e => s!"var {commas xs} {tyText t}{match e with | some e => (if F == "dropped: a var's value" then "" else " = " ++ eAt e header) | none => ""}"
  | .set ls es => let d := if ls.length > 1 && es.length > 1 then 2 else 1; (if F == "swapped: assignment" then s!"{commas (es.map (eAt · header d))} = {commas (ls.map (eAt · header d))}" else s!"{commas (ls.map (eAt · header d))} = {commas (es.map (eAt · header d))}")
  | .setOp o l e => (if F == "dropped: an assigning operator" then s!"{eAt l header} = {eAt e header}" else s!"{eAt l header} {o}= {eAt e header}")
  | .inc o l => (if F == "swapped: increment and decrement" then s!"{eAt l header 2}{if o == "+" then "--" else "++"}" else s!"{eAt l header 2}{o}{o}")
  | .ret [] => "return"
  | .ret es => (if F == "dropped: returned values" then "return" else s!"return {commas (es.map (eAt · header))}")
  | .run e => eAt e header
  | .brk => (if F == "swapped: break and continue" then "continue" else "break")
  | .cont => "continue"
  | _ => "?"
partial def sLines (s : S) : List String :=
  let body (b : List S) : List String := inner (b.flatMap sLines)
  let before (init : Option S) : String := match init with | some s => sShort s true ++ "; " | none => ""
  let cases (head : String) (cs : List (String × List S)) (d : Option (List S)) : List String :=
    [s!"switch {head}\{"] ++ (if F == "swapped: cases" then cs.reverse else cs).flatMap (fun (l, b) => s!"case {l}:" :: body b) ++ (if F == "dropped: default" then [] else (match d with | some d => "default:" :: body d | none => [])) ++ ["}"]
  match s with
  | .block b => (if F == "dropped: a block's braces" then body b else ["{"] ++ body b ++ ["}"])
  | .ifS init q a b =>
    [s!"if {before (if F == "dropped: if's init" then none else init)}{eAt q true} \{"] ++ body (if F == "swapped: branches" then b else a) ++ match (if F == "swapped: branches" then a else b) with
      | [] => ["}"]
      | [s@(.ifS ..)] => match sLines s with | l :: ls => (if F == "dropped: else if's init" then ("} else if " ++ eText q ++ " {") :: ls else ("} else " ++ l) :: ls) | [] => []
      | b => (if F == "dropped: else" then ["}"] else ["} else {"] ++ body b ++ ["}"])
  | .forS none q none b => [s!"for {(if F == "dropped: a while's condition" then "" else (match q with | some q => eAt q true ++ " " | none => ""))}\{"] ++ body b ++ ["}"]
  | .forS init q post b =>
    [s!"for {(if F == "dropped: for's init" then "" else (match init with | some s => sShort s true | none => ""))}; {(if F == "dropped: for's condition" then "" else ((q.map (eAt · true)).getD ""))}; {(if F == "dropped: for's post" then "" else (match post with | some s => sShort s true ++ " " | none => ""))}\{"] ++ body b ++ ["}"]
  | .range i x e b => [s!"for {if x.isEmpty then i else (if F == "swapped: names of a range" then s!"{x}, {i}" else s!"{i}, {x}")} := range {eAt e true} \{"] ++ body b ++ ["}"]
  | .switch e cs d => cases (match e with | some e => eAt e true ++ " " | none => "") (cs.map fun (es, b) => (commas ((if F == "swapped: labels" then es.reverse else es).map E.text), b)) d
  | .typeSwitch y e cs d => cases (s!"{(if F == "dropped: a type switch's name" then "" else match y with | some y => y ++ " := " | none => "")}{eHead e 1}.(type) ") (cs.map fun (ts, b) => (commas ((if F == "swapped: types of a case" then ts.reverse else ts).map tyText), b)) d
  | s => [sShort s]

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
def docs (ls : List String) : List String := (if F == "dropped: comments" then ([] : List String).map else (lists (indented ls)).map) fun l => if l.isEmpty then "//" else if l.startsWith "\t" then "//" ++ l else (if F == "dropped: a comment's marks" then l else s!"// {l}")

/-- The fields of a struct, their types below each other from one comment to the next. -/
def fields (fs : List Field) : List String :=
  let rec go : List Field → List (List Field)
    | [] => []
    | f :: fs => match go fs with
      | (g :: gs) :: r => if g.doc.isEmpty then (f :: g :: gs) :: r else [f] :: (g :: gs) :: r
      | r => [f] :: r
  (if F == "swapped: fields of a struct" then (go fs).reverse.flatMap else (go fs).flatMap) fun run =>
    let n := (run.map (·.name.length)).foldl max 0
    run.flatMap fun f => (if F == "dropped: a field's comment" then [] else docs f.doc) ++ [s!"{f.name}{"".pushn ' ' (n + 1 - f.name.length)}{tyText f.type}"]
/-- `[A, B any]` -/
def anyOf (gs : List String) : String := if gs.isEmpty then "" else (if F == "dropped: type parameters" then "" else s!"[{commas gs} any]")
def paramText (p : String × Ty) : String := if p.1.isEmpty then tyText p.2 else (if F == "dropped: a parameter's name" then tyText p.2 else s!"{p.1} {tyText p.2}")
def fnLines (f : Fn) : List String :=
  let recv := match f.recv with | some p => (if F == "dropped: receiver" then "" else s!"({paramText p}) ") | none => ""
  let head := s!"func {recv}{f.name}{anyOf f.generics}({(if F == "swapped: parameters" then commas (f.params.reverse.map paramText) else commas (f.params.map paramText))}){(if F == "dropped: results" then "" else tyText.given f.rets)} \{"
  docs f.doc ++ if f.body.isEmpty then [head ++ "}"] else [head] ++ inner (f.body.flatMap sLines) ++ ["}"]
def itemLines : Item → List String
  | .struct d n gs fs => docs d ++ if fs.isEmpty then [s!"type {n}{anyOf gs} struct\{}"] else [s!"type {n}{anyOf gs} struct \{"] ++ inner (fields fs) ++ ["}"]
  | .enum d n cs => docs d ++ [s!"type {n} uint8", "", "const ("] ++ inner (match cs with | c :: cs => (if F == "dropped: an enum's constants" then (if F == "dropped: iota" then s!"{c} {n} = 0" else s!"{c} {n} = iota") :: [] else (if F == "dropped: iota" then s!"{c} {n} = 0" else s!"{c} {n} = iota") :: cs) | [] => []) ++ [")"]
  | .iface d n gs m => docs d ++ [s!"type {n}{anyOf gs} interface\{ {m}({commas (if F == "swapped: an iface's arguments" then gs.reverse else gs)}) }"]
  | .const d n e => docs d ++ [(if F == "dropped: a constant's value" then s!"const {n} = 0" else s!"const {n} = {eText e}")]
  | .var d n t => docs d ++ [(if F == "dropped: a variable's type" then s!"var {n} int" else s!"var {n} {tyText t}")]
  | .fn f => fnLines f
/-- `imports`: the name that the file has for a package, or none, and the package. -/
def file (top : List String) (package : String) (imports : List (String × String)) (items : List Item) : String :=
  let imps := imports.map fun (a, p) => s!"import {if a.isEmpty || F == "dropped: an import's name" then "" else a ++ " "}{strText p}"
  "\n".intercalate (top ++ [s!"package {package}"] ++ (if F == "dropped: imports" then [] else (if imps.isEmpty then [] else "" :: imps)) ++ items.flatMap (fun i => "" :: itemLines i) ++ [""])

def faults : List String := ["dropped: type arguments of a type", "dropped: a pointer", "dropped: a slice", "dropped: an array's length", "dropped: dots of a type", "swapped: parameters of a func", "no parentheses: several results", "escape: quote", "escape: backslash", "escape: newline", "escape: tab", "escape: beyond ASCII", "escape: delete", "dropped: type arguments", "dropped: an operator", "swapped: operands", "swapped: arguments", "no parentheses: a number before dots", "dropped: dots", "no parentheses: a conversion's type", "no parentheses: a conversion to a slice of funcs", "swapped: index and indexed", "dropped: a slice's third", "dropped: a literal's key", "dropped: an asserted type", "no parentheses: an operand", "no parentheses: a number before a dot", "dropped: a var's value", "swapped: assignment", "dropped: an assigning operator", "swapped: increment and decrement", "dropped: returned values", "swapped: break and continue", "dropped: a block's braces", "dropped: else", "dropped: else if's init", "swapped: names of a range", "swapped: cases", "dropped: default", "dropped: a type switch's name", "dropped: a comment's marks", "dropped: comments", "swapped: fields of a struct", "dropped: a parameter's name", "dropped: type parameters", "dropped: receiver", "swapped: parameters", "dropped: results", "dropped: an enum's constants", "dropped: iota", "dropped: a constant's value", "dropped: a variable's type", "dropped: imports", "swapped: bounds of a slice", "swapped: fields of a literal", "dropped: if's init", "swapped: branches", "swapped: an iface's arguments", "swapped: declared names", "swapped: labels", "swapped: types of a case", "dropped: a field's comment", "dropped: an import's name", "no parentheses: a literal before a block", "dropped: a while's condition", "dropped: for's init", "dropped: for's condition", "dropped: for's post"]

end PrinterTest.GoFaulty
