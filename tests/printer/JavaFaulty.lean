import Leanto.Backend.Java.JavaAst
/-!
# Java's printer with one fault

The writing of JavaAst.lean again, with a place for each fault. With no fault it writes what that writes, which Java.lean checks of every tree:
the copy can't come to differ from it unnoticed. Its functions have names of their own, so that none of them calls JavaAst.lean's.
-/
namespace PrinterTest.JavaFaulty
open Leanto.Backend.Java.Ast

class Fault where
  name : String
variable [Fault]
def on (f : String) : Bool := Fault.name == f
/-- `wrong` if this is the fault. -/
def unless_ {α} (f : String) (wrong right : α) : α := if on f then wrong else right

def anglesT (xs : List String) : String := if xs.isEmpty then "" else unless_ "dropped: angle brackets" (commas xs) s!"<{commas xs}>"
partial def tyText : Ty → String
  | .app c as => c ++ unless_ "dropped: type arguments" "" (anglesT ((unless_ "swapped: type arguments" as.reverse as).map tyText))
  | .arr t => tyText t ++ unless_ "dropped: an array of a type" "" "[]"
  | .dots t => tyText t ++ unless_ "dropped: dots" "" "..."
  | .any => unless_ "wrong: any" "Object" "?"
  | .sub t => unless_ "dropped: extends" "" "? extends " ++ tyText t

def charText (quote c : Char) : String :=
  let n := c.toNat
  let unit (n : Nat) : String := let h := String.ofList (Nat.toDigits 16 n); "\\u" ++ "".pushn '0' (4 - h.length) ++ h
  if (c == quote && !on "escape: quote") || (c == '\\' && !on "escape: backslash") then "\\" ++ c.toString
  else if c == '\n' then unless_ "escape: newline" c.toString "\\n" else if c == '\r' then unless_ "escape: return" c.toString "\\r"
  else if c == '\t' then unless_ "escape: tab" "t" "\\t"
  else if 32 ≤ n && n < unless_ "escape: delete" 128 127 then c.toString else if n < 0x10000 then unless_ "escape: beyond ASCII" c.toString (unit n)
  else unit (0xD800 + (n - 0x10000) / 0x400) ++ unless_ "dropped: the second half of a character" "" (unit (0xDC00 + (n - 0x10000) % 0x400))
def strText (s : String) : String := "\"" ++ String.join (s.toList.map (charText '"')) ++ "\""
def intText (n : Nat) (long : Bool) : String :=
  if !long then toString n else if n < 2 ^ 63 then s!"{n}" ++ unless_ "dropped: L" "" "L"
  else unless_ "wrong: decimal of all bits" s!"{n}" ("0x" ++ String.ofList (Nat.toDigits 16 n)) ++ "L"

mutual
partial def eText (e : E) : String :=
  let args (es : List E) : String := commas ((unless_ "swapped: arguments" es.reverse es).map eText)
  match e with
  | .id x => x
  | .int n long => intText n long
  | .chr c => s!"'{charText '\'' c}'"
  | .str s => strText s
  | .un o e => unless_ "dropped: a unary operator" "" o ++ eInner e
  | .bin o a b => let (a, b) := unless_ "swapped: operands" (b, a) (a, b); s!"{eInner a} {o} {eInner b}"
  | .cond q a b => let (a, b) := unless_ "swapped: branches of ?:" (b, a) (a, b); s!"{eInner q} ? {eInner a} : {eInner b}"
  | .call f es => s!"{eInner f}({args es})"
  | .mem e f => s!"{eHead e}.{f}"
  | .idx e i => let (e, i) := unless_ "swapped: index and indexed" (i, e) (e, i); s!"{eHead e}[{eText i}]"
  | .new c diamond es => s!"new {c}{unless_ "dropped: the diamond" "" (if diamond then "<>" else "")}({args es})"
  | .array t n =>
    let (u, more) := t.element
    unless_ "wrong: the size of an array of arrays after its brackets" s!"new {tyText t}[{eText n}]" s!"new {tyText u}[{eText n}]{more}"
  | .type t => tyText t ++ unless_ "dropped: .class" "" ".class"
  | .is e t y => s!"{eInner e} instanceof {tyText t}{unless_ "dropped: a pattern's name" "" (match y with | some y => " " ++ y | none => "")}"
  | .cast t e => unless_ "dropped: a cast" "" s!"({tyText t}) " ++ eInner e
  | .lambda x e => s!"{x} -> {eInner e}"
partial def eInner (e : E) : String := if e.closed then eText e else unless_ "no parentheses: an operand" (eText e) s!"({eText e})"
partial def eHead (e : E) : String := match e with | .int .. => unless_ "no parentheses: a number before a dot" (eText e) s!"({eText e})" | e => eInner e
end

def indent (b : List String) : List String := b.map fun l => if l.isEmpty then l else "  " ++ l
partial def sLines (s : S) : List String :=
  let body (b : List S) : List String := indent (b.flatMap sLines)
  match s with
  | .decl x t e => [s!"{tyText t} {x}{unless_ "dropped: a variable's value" "" (match e with | some e => " = " ++ eText e | none => "")};"]
  | .set l e => let (l, e) := unless_ "swapped: assignment" (e, l) (l, e); [s!"{eText l} = {eText e};"]
  | .ret e => [unless_ "dropped: return" "" "return " ++ s!"{eText e};"]
  | .throw e => [unless_ "wrong: throw" "return " "throw " ++ s!"{eText e};"]
  | .run e => [s!"{eText e};"]
  | .cont => [unless_ "wrong: continue" "break;" "continue;"]
  | .block b => unless_ "dropped: a block's braces" (body b) (["{"] ++ body b ++ ["}"])
  | .ifS q a b =>
    let (a, b) := unless_ "swapped: branches" (b, a) (a, b)
    [s!"if ({eText q}) \{"] ++ body a ++ match unless_ "dropped: else" [] b with
      | [] => ["}"]
      | [s@(.ifS ..)] => match sLines s with | l :: ls => (if on "dropped: else of else if" then "}" :: l :: ls else ("} else " ++ l) :: ls) | [] => []
      | b => ["} else {"] ++ body b ++ ["}"]
  | .whileS q b => [s!"while ({eText q}) \{"] ++ body b ++ ["}"]
  | .forS t x e b => let (x, e') := unless_ "swapped: a loop's name and what it goes over" (eText e, x) (x, eText e); [s!"for ({tyText t} {x} : {e'}) \{"] ++ body b ++ ["}"]
  | .switch e cs d =>
    let case (head : String) (b : List S) : List String := [s!"{head} -> \{"] ++ body b ++ ["}"]
    [s!"switch ({eText e}) \{"] ++ indent ((unless_ "swapped: cases" cs.reverse cs).flatMap (fun (c, b) =>
        case (match c with | .consts cs => s!"case {commas (unless_ "swapped: constants" cs.reverse cs)}" | .type t y => s!"case {tyText t} {y}") b) ++
      (match unless_ "dropped: default" none d with | some d => case "default" d | none => [])) ++ ["}"]

def docText (ls : List String) : List String :=
  match ls.map fun l => let l := unless_ "no escape: a comment's backslash" l (l.replace "\\" "&#92;"); unless_ "no escape: a comment's end" l (l.replace "*/" "*&#47;") with
  | [] => []
  | [l] => unless_ "dropped: a comment of one line" [] [s!"/** {l} */"]
  | ls => ["/**"] ++ ls.map (fun l => if l.isEmpty then " *" else unless_ "dropped: a comment's stars" " " " * " ++ l) ++ [unless_ "dropped: a comment's end" "" " */"]
def paramsT (ps : List (String × Ty)) : String := commas ((unless_ "swapped: parameters" ps.reverse ps).map fun (x, t) => s!"{tyText t} {x}")
def mLines (m : Method) : List String :=
  docText m.doc ++ unless_ "dropped: notes" [] m.notes ++ [s!"{m.mods}{if m.generics.isEmpty then "" else unless_ "dropped: a method's type parameters" "" (" " ++ anglesT m.generics)} {tyText m.gives} {m.name}({paramsT m.params}) \{"] ++ indent (m.body.flatMap sLines) ++ ["}"]
partial def itemLines (i : Item) : List String :=
  let has (is : List Item) : List String := indent ([""].intercalate (is.map itemLines)) ++ ["}"]
  let types (w : String) (ts : List Ty) : String := if ts.isEmpty then "" else unless_ "dropped: what is extended" "" s!" {w} {commas (ts.map tyText)}"
  match i with
  | .field doc mods t x e => docText doc ++ [s!"{mods} {tyText t} {x}{unless_ "dropped: a field's value" "" (match e with | some e => " = " ++ eText e | none => "")};"]
  | .ctor notes mods n ps b =>
    let head := s!"{mods} {n}{match ps with | some ps => s!"({paramsT ps})" | none => unless_ "wrong: a short constructor with a list" "()" ""}"
    unless_ "dropped: notes of a constructor" [] notes ++ if b.isEmpty then [head ++ " {}"] else [head ++ " {"] ++ indent (b.flatMap sLines) ++ ["}"]
  | .method m => mLines m
  | .enum doc n cs => docText doc ++ [s!"public enum {n} \{ {commas (unless_ "swapped: an enum's constants" cs.reverse cs)} }"]
  | .record doc mods n gs fs of is =>
    let head := s!"{mods} {n}{unless_ "dropped: a record's type parameters" "" (anglesT gs)}({paramsT fs}){types "implements" of}"
    docText doc ++ if is.isEmpty then [head ++ " {}"] else [head ++ " {"] ++ has (unless_ "dropped: a record's members" [] is)
  | .union doc n gs is => docText doc ++ [s!"public {unless_ "dropped: sealed" "" "sealed "}interface {n}{anglesT gs} \{"] ++ has is
  | .cls doc mods n gs ext of is =>
    docText doc ++ [s!"{mods} {n}{unless_ "dropped: a class's type parameters" "" (anglesT gs)}{types "extends" ext.toList}{types "implements" of} \{"] ++ has (unless_ "swapped: members" is.reverse is)
def fileText (f : File) : String :=
  "\n".intercalate (unless_ "dropped: the note above" [] (f.note.map ("// " ++ ·)) ++ [s!"package {f.package};", ""] ++
    unless_ "dropped: imports" [] (f.imports.map (s!"import {·};")) ++ (if f.imports.isEmpty then [] else [""]) ++
    itemLines (Item.cls f.doc "public final class" f.name [] none [] f.has) ++ [""])

def faults : List String :=
  ["dropped: angle brackets", "dropped: type arguments", "swapped: type arguments", "dropped: an array of a type", "dropped: dots", "wrong: any",
   "dropped: extends", "escape: quote", "escape: backslash", "escape: newline", "escape: return", "escape: tab", "escape: delete", "escape: beyond ASCII",
   "dropped: L", "wrong: decimal of all bits", "swapped: arguments", "dropped: a unary operator", "swapped: operands", "swapped: branches of ?:",
   "swapped: index and indexed", "dropped: the diamond", "wrong: the size of an array of arrays after its brackets", "dropped: .class",
   "dropped: a pattern's name", "dropped: a cast", "no parentheses: an operand", "no parentheses: a number before a dot", "dropped: a variable's value", "swapped: assignment",
   "dropped: return", "wrong: throw", "wrong: continue", "dropped: a block's braces", "swapped: branches", "dropped: else", "dropped: else of else if",
   "swapped: a loop's name and what it goes over", "swapped: cases", "swapped: constants", "dropped: default", "no escape: a comment's backslash",
   "no escape: a comment's end", "dropped: a comment of one line", "dropped: a comment's stars", "dropped: a comment's end", "swapped: parameters",
   "dropped: notes", "dropped: a method's type parameters", "dropped: what is extended", "dropped: a field's value", "dropped: notes of a constructor",
   "wrong: a short constructor with a list", "swapped: an enum's constants", "dropped: a record's type parameters", "dropped: a record's members",
   "dropped: sealed", "dropped: a class's type parameters", "swapped: members", "dropped: the note above", "dropped: imports"]

end PrinterTest.JavaFaulty
