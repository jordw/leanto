import Leanto.Backend.Python.PyRtTree
/-!
# Python's printer with one fault

The writing of PySyntax.lean and of PyRtTree.lean again, with a place for each fault. With no fault it writes what they write, which
Python.lean checks of every tree: the copy can't come to differ from them unnoticed.
-/
namespace PrinterTest.PythonFaulty
open Leanto.Backend.Python
open Leanto.Backend (Dyn.Rt.Stm)
open Leanto.Backend.Check.Code (X S)

class Fault where
  name : String
variable [Fault]
def F : String := Fault.name
/-- Whether the fault is this one. -/
def is (f : String) : Bool := F == f
/-- `a`, or with the fault `f`, `b`. -/
def unless_ {α} (f : String) (a b : α) : α := if F == f then b else a
def turned {α} (f : String) (l : List α) : List α := if F == f then l.reverse else l

def quote (s : String) : String :=
  let full (n : Nat) : String := let h := hex n; "".pushn '0' (8 - h.length) ++ h
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then unless_ "escape: quote" "\\\"" "\"" else if c == '\\' then unless_ "escape: backslash" "\\\\" "\\"
    else if c == '\n' then unless_ "escape: newline" "\\n" "n" else if c == '\t' then unless_ "escape: tab" "\\t" "t"
    else if 32 ≤ c.toNat && (c.toNat < 127 || (is "escape: delete" && c.toNat == 127)) then c.toString
    else if is "escape: beyond ASCII" && c.toNat ≥ 0xa0 then c.toString
    else unless_ "escape: a number of a character" ("\\U" ++ full c.toNat) ("\\u" ++ hex c.toNat)) ++ "\""

partial def tyText : PyTy → String
  | .name n as => n ++ if as.isEmpty || is "dropped: a type's arguments" then "" else s!"[{", ".intercalate ((turned "swapped: a type's arguments" as).map tyText)}]"
  | .lits ls => s!"Literal[{", ".intercalate ((turned "swapped: literals" ls).map quote)}]"
  | .many t => s!"tuple[{tyText t}{unless_ "dropped: a tuple type's ellipsis" ", ..." ""}]"
  | .union ts => (unless_ "wrong: a union's bar" " | " " & ").intercalate ((turned "swapped: members of a union" ts).map tyText)
  | .fn ps r => s!"collections.abc.Callable[[{", ".intercalate ((turned "swapped: parameters of a function type" ps).map tyText)}], {tyText r}]"

def closed (e : X) : Bool := match e with
  | .isA _ [t] _ => !ofType.contains t
  | e => Leanto.Backend.Python.X.closed e
def intText (n : Nat) : String :=
  if is "wrong: every number in decimal" || n < 10 ^ 640 then toString n else unless_ "dropped: a long number's 0x" "0x" "" ++ hex n

mutual
partial def xText (e : X) : String :=
  let args (es : List X) : String := ", ".intercalate (es.map xText)
  match e with
  | .id x => x
  | .int n _ => intText n
  | .str s => quote s
  | .isNull e => s!"{inner e} {unless_ "wrong: == for is" "is" "=="} None"
  | .un "!" (.isNull e) => s!"{inner e} is{unless_ "dropped: the not of is not" " not" ""} None"
  | .un "!" (.call (.id "in") (x :: es)) => s!"{inner x} {unless_ "dropped: the not of not in" "not " ""}in {xText (.tup es)}"
  | .call (.id "in") (x :: es) => s!"{inner x} in {xText (.tup es)}"
  | .un "!" (.isA e [t] y) =>
    if ofType.contains t then s!"type({xText e}) is{unless_ "dropped: the not of type() is not" " not" ""} {t}"
    else s!"{unless_ "dropped: the not of isinstance" "not " ""}{xText (.isA e [t] y)}"
  | .isA e [t] _ => if ofType.contains t then (if is "wrong: isinstance for type()" then s!"isinstance({xText e}, {t})" else s!"type({xText e}) is {t}") else s!"isinstance({xText e}, {t})"
  | .isA e ts _ => s!"isinstance({xText e}, ({", ".intercalate (turned "swapped: classes" ts)}))"
  | .un "!" e => s!"{unless_ "dropped: a not" "not " ""}{inner e}"
  | .un o e => s!"{unless_ "dropped: a minus" o ""}{inner e}"
  | .bin "&" a (.int n _) => s!"{inner a} & {unless_ "dropped: a mask's 0x" "0x" ""}{hex n}"
  | .bin o a b =>
    let left := match a with | .bin p _ _ => if p == o && (leftmost.contains o || is "no parentheses: left of the same operator") then xText a else inner a | _ => inner a
    let right := match b with | .bin p _ _ => if p == o && is "no parentheses: right of the same operator" then xText b else inner b | _ => inner b
    if is "swapped: operands" then s!"{right} {word o} {left}" else s!"{left} {word o} {right}"
  | .cond q a b => if is "swapped: arms of a conditional" then s!"{inner b} if {inner q} else {inner a}" else s!"{inner a} if {inner q} else {inner b}"
  | .mem e f => s!"{head e}.{f}"
  | .idx e i => s!"{head e}[{xText i}]"
  | .slice e i j => if is "swapped: bounds of a slice" then s!"{head e}[{inner j} : {inner i}]" else s!"{head e}[{inner i} : {inner j}]"
  | .tup [e] => s!"({xText e}{unless_ "dropped: the comma of a tuple of one" "," ""})"
  | .tup es => s!"({", ".intercalate (turned "swapped: a tuple's" (es.map xText))})"
  | .arr es => if is "wrong: a tuple for a list" then s!"({args es})" else s!"[{", ".intercalate (turned "swapped: a list's" (es.map xText))}]"
  | .kw f e => if is "dropped: a keyword's name" then xText e else s!"{f}={xText e}"
  | .obj "lambda" [(y, q)] => s!"lambda {unless_ "dropped: a lambda's parameter" y ""}: {xText q}"
  | .new c es => s!"{c}({args es})"
  | .call f es => s!"{head f}({", ".intercalate (turned "swapped: arguments" (es.map xText))})"
  | _ => "?"
partial def inner (e : X) : String := if closed e || is "no parentheses: an operand" then xText e else s!"({xText e})"
partial def head (e : X) : String := match e with
  | .int .. => if is "no parentheses: a number before a dot" then xText e else s!"({xText e})"
  | e => if is "no parentheses: before a dot" then xText e else inner e
end

def innerL (b : List String) : List String :=
  if b.isEmpty then (if is "dropped: pass" then [] else ["    pass"]) else b.map fun l => if l.isEmpty then l else "    " ++ l
mutual
partial def sLines : S → List String
  | .decl x t none => if is "dropped: a variable without a value" then [] else [s!"{x}: {t}"]
  | .decl x t (some e) => [s!"{x}{unless_ "dropped: an annotation" s!": {t}" ""} = {xText e}"]
  | .set x e => [s!"{x} = {xText e}"]
  | .ret e => [if is "dropped: a return" then xText e else s!"return {xText e}"]
  | .run (.call (.id "raise") [e]) => [if is "wrong: return for raise" then s!"return {xText e}" else s!"raise {xText e}"]
  | .cont => [unless_ "wrong: break for continue" "continue" "break"]
  | .block b => b.flatMap sLines
  | .loop b => unless_ "wrong: if for while" "while True:" "if True:" :: (if is "dropped: a loop's indentation" then "    pass" :: b.flatMap sLines else innerL (b.flatMap sLines))
  | .ifS q a b =>
    let (a, b) := if is "swapped: branches" then (b, a) else (a, b)
    s!"if {xText q}:" :: innerL (a.flatMap sLines) ++ orElse b
  | _ => ["?"]
partial def orElse : List S → List String
  | [] => []
  | [.ifS q a b] => if is "dropped: an elif" then orElse b else unless_ "wrong: if for elif" s!"elif {xText q}:" s!"if {xText q}:" :: innerL (a.flatMap sLines) ++ orElse b
  | b => if is "dropped: else" then b.flatMap sLines else "else:" :: innerL (b.flatMap sLines)
end

def comment (ls : List String) : List String := if is "dropped: comments" then [] else ls.map fun l => if l.isEmpty then "#" else s!"# {l}"
def docstring (ls : List String) : List String :=
  match ls.map fun l => let l := unless_ "escape: a docstring's backslash" (l.replace "\\" "\\\\") l
      unless_ "escape: a docstring's quotes" (l.replace "\"\"\"" "\\\"\\\"\\\"") l with
  | [] => []
  | [l] => [s!"\"\"\"{l}{if l.endsWith "\"" then unless_ "dropped: the space after a quote" " " "" else ""}\"\"\""]
  | l :: ls => s!"\"\"\"{l}" :: (if is "dropped: a docstring's later lines" then [] else ls) ++ ["\"\"\""]
def generic (n : String) (ps : List String) : String := if is "dropped: type parameters" then n else tyText (.name n (ps.map .simple))

def itemLines : PyItem → List String
  | .alias d n ps t => comment d ++ [s!"type {generic n ps} = {tyText t}"]
  | .record d n ps fs cs => comment d ++ (if is "dropped: a record's decorator" then [] else ["@rt.record"]) ++ [s!"class {generic n ps}:"] ++
      innerL ((turned "swapped: fields" fs).map (fun (f, t) => s!"{f}: {tyText t}") ++
      if cs.isEmpty || is "dropped: checks" then [] else ["", "def __post_init__(self) -> None:"] ++ innerL (cs.flatMap sLines))
  | .func d f ts r =>
    let ps := (f.args.zip ts).map fun (x, t) => if is "dropped: a parameter's type" then x else s!"{x}: {tyText t}"
    s!"def {f.name}({", ".intercalate (turned "swapped: parameters" ps)}){unless_ "dropped: a result's type" s!" -> {tyText r}" ""}:" ::
      innerL (docstring d ++ f.body.flatMap sLines)

def fileText (f : PyFile) : String :=
  let uses (p : PyTy → Bool) : Bool := f.types.any (PyTy.has p)
  let all := (turned "swapped: exports" f.all).map quote
  "\n".intercalate <|
    ["# Generated by leanto. Do not edit.", "# The checks of what other code passes in do not trust its types.",
     "# pyright: reportUnnecessaryIsInstance=false, reportUnnecessaryComparison=false, reportUnknownArgumentType=false, reportUnknownMemberType=false, reportUnknownVariableType=false",
     "# This is the text that was proved, which a linter's changes would not be.", "# ruff: noqa"] ++
    (if f.imports.isEmpty then [] else ["# The functions of other generated files are called behind those checks.", "# pyright: reportPrivateUsage=false"]) ++
    (if is "dropped: the future import" then [] else ["from __future__ import annotations"]) ++ [""] ++
    (if uses (· matches .fn ..) && !is "dropped: the collections import" then ["import collections.abc", ""] else []) ++
    (if uses (· matches .lits _) && !is "dropped: the Literal import" then ["from typing import Literal", ""] else []) ++
    [s!"from {unless_ "wrong: the runtime's package" f.rt "."} import rt"] ++
    f.imports.map (fun (g, p, m) => s!"from {p} import {m}{unless_ "dropped: an import's name" s!" as {g}" ""}") ++ [""] ++
    (if all.length ≤ 3 then [s!"__all__ = [{", ".intercalate all}]"] else "__all__ = [" :: all.map (s!"    {·}{unless_ "dropped: commas between exports" "," ""}") ++ ["]"]) ++
    f.items.flatMap (fun i => ["", ""] ++ itemLines i) ++ [""]

partial def rtLines : Leanto.Backend.Python.RtS → List String
  | .set x t e => [s!"{x}{match t with | some t => unless_ "dropped: a runtime annotation" (": " ++ tyText t) "" | none => ""} = {xText e}"]
  | .unpack xs e => [s!"{match turned "swapped: unpacked names" xs with | [] => "()" | [x] => x ++ unless_ "dropped: the comma of one unpacked name" "," "" | xs => ", ".intercalate xs} = {xText e}"]
  | .push x e => [s!"{x}.{unless_ "wrong: extend for append" "append" "extend"}({xText e})"]
  | .run e => [xText e]
  | .setAt x i e => [s!"{x}[{xText i}] = {xText e}"]
  | .setF x f e => [s!"{unless_ "dropped: the object of a field that is set" (x ++ ".") ""}{f} = {xText e}"]
  | .ret e => [s!"return {xText e}"]
  | .raise e bare => [s!"raise {xText e}{if bare then unless_ "dropped: from None" " from None" "" else ""}"]
  | .cont => ["continue"]
  | .ifS q a b => s!"if {xText q}:" :: block a ++ if b.isEmpty || is "dropped: a runtime else" then [] else "else:" :: block b
  | .whileS q b => s!"while {xText q}:" :: block b
  | .forS x e b => s!"for {x} in {unless_ "wrong: a for's sequence" (xText e) s!"reversed({xText e})"}:" :: block b
  | .tryS b cs h => "try:" :: block b ++ s!"except {match cs with | [c] => c | cs => s!"({", ".intercalate (if is "dropped: an exception's class" then cs.drop 1 else cs)})"}:" :: block h
where block (b : List Leanto.Backend.Python.RtS) : List String := innerL (b.flatMap rtLines)
def fnLines (f : RtFn) (self := false) : List String :=
  let ps := (if self && !is "dropped: self" then ["self"] else []) ++ f.params.map (fun (x, t) => s!"{x}: {tyText t}") ++
    f.rest.toList.map fun (x, t) => s!"{unless_ "dropped: the star of the rest" "*" ""}{x}: {tyText t}"
  (if is "dropped: a decorator" then [] else f.with_.map (fun e => "@" ++ xText e)) ++ s!"def {generic f.name f.generics}({", ".intercalate ps}) -> {tyText f.ret}:" ::
    innerL (docstring f.doc ++ f.body.flatMap rtLines)
def rtItemLines : RtItem → List String
  | .comment ls => comment ls
  | .alias d n ps t => comment d ++ [s!"type {generic n ps} = {tyText t}"]
  | .record d n ps base fs => "@record" :: s!"class {generic n ps}{match base with | some b => unless_ "dropped: a base class" s!"({b})" "" | none => ""}:" ::
      innerL (if d.isEmpty && fs.isEmpty then [] else docstring d ++ [""] ++ fs.map fun (f, t) => s!"{f}: {tyText t}")
  | .cls d n ss fs => s!"class {n}:" :: innerL (docstring d ++ ["", s!"__slots__ = {xText (.tup ((if is "dropped: a slot" then ss.drop 1 else ss).map .str))}"] ++ fs.flatMap fun f => "" :: fnLines f true)
  | .fn f => fnLines f

def faults : List String := ["escape: quote", "escape: backslash", "escape: newline", "escape: tab", "escape: delete", "escape: beyond ASCII",
  "escape: a number of a character", "dropped: a type's arguments", "swapped: a type's arguments", "swapped: literals",
  "dropped: a tuple type's ellipsis", "wrong: a union's bar", "swapped: members of a union", "swapped: parameters of a function type",
  "wrong: == for is", "dropped: the not of is not", "dropped: the not of not in", "dropped: the not of type() is not",
  "dropped: the not of isinstance", "wrong: isinstance for type()", "swapped: classes", "dropped: a not", "dropped: a minus", "dropped: a mask's 0x",
  "no parentheses: left of the same operator", "no parentheses: right of the same operator", "swapped: operands", "swapped: arms of a conditional",
  "swapped: bounds of a slice", "dropped: the comma of a tuple of one", "swapped: a tuple's", "wrong: a tuple for a list", "swapped: a list's",
  "dropped: a keyword's name", "dropped: a lambda's parameter", "swapped: arguments", "no parentheses: an operand",
  "no parentheses: a number before a dot", "no parentheses: before a dot", "dropped: pass", "dropped: a variable without a value",
  "dropped: an annotation", "dropped: a return", "wrong: return for raise", "wrong: break for continue", "wrong: if for while",
  "dropped: a loop's indentation", "swapped: branches", "dropped: an elif", "wrong: if for elif", "dropped: else", "dropped: comments",
  "escape: a docstring's backslash", "escape: a docstring's quotes", "dropped: the space after a quote", "dropped: a docstring's later lines",
  "dropped: type parameters", "dropped: a record's decorator", "swapped: fields", "dropped: checks", "dropped: a parameter's type",
  "swapped: parameters", "dropped: a result's type", "swapped: exports", "dropped: the future import", "dropped: the collections import",
  "dropped: the Literal import", "wrong: the runtime's package", "dropped: an import's name", "dropped: commas between exports",
  "dropped: a runtime annotation", "swapped: unpacked names", "wrong: extend for append", "dropped: the object of a field that is set",
  "dropped: from None", "dropped: a runtime else", "wrong: a for's sequence", "dropped: an exception's class", "dropped: self",
  "dropped: the star of the rest", "dropped: a decorator", "dropped: a base class", "dropped: a slot",
  "wrong: every number in decimal", "dropped: a long number's 0x", "dropped: the comma of one unpacked name"]

end PrinterTest.PythonFaulty
