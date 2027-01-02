import Leanto.Backend.Ruby.RbRtTree
/-!
# Ruby's printer with one fault

The writing of RbSyntax.lean and of RbRtTree.lean again, with a place for each fault. With no fault it writes what they write, which
Ruby.lean checks of every tree: the copy can't come to differ from them unnoticed.
-/
namespace PrinterTest.RubyFaulty
open Leanto.Backend.Ruby
open Leanto.Backend (Dyn.Rt.Stm)
open Leanto.Backend.Check.Read (X S Fun)

class Fault where
  name : String
variable [Fault]
def F : String := Fault.name
def is (f : String) : Bool := F == f
/-- `a`, or with the fault `f`, `b`. -/
def unless_ {α} (f : String) (a b : α) : α := if F == f then b else a
def turned {α} (f : String) (l : List α) : List α := if F == f then l.reverse else l
def without {α} (f : String) (l : List α) : List α := if F == f then l.drop 1 else l

def quote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then unless_ "escape: quote" "\\\"" "\"" else if c == '\\' then unless_ "escape: backslash" "\\\\" "\\"
    else if c == '#' then unless_ "escape: hash" "\\#" "#" else if c == '\n' then unless_ "escape: newline" "\\n" "n"
    else if c == '\t' then unless_ "escape: tab" "\\t" "t"
    else if 32 ≤ c.toNat && (c.toNat < 127 || (is "escape: delete" && c.toNat == 127)) then c.toString
    else if is "escape: beyond ASCII" && c.toNat ≥ 0xa0 then c.toString
    else unless_ "escape: a number of a character" ("\\u{" ++ hex c.toNat ++ "}") ("\\x{" ++ hex c.toNat ++ "}")) ++ "\""

def closed (e : X) : Bool := Leanto.Backend.Ruby.X.closed e

mutual
partial def xText (e : X) : String :=
  let args (es : List X) : String := ", ".intercalate (es.map xText)
  let given (es : List X) : String :=
    let es' := es.filter (!· matches .obj "lambda" _)
    (if es'.isEmpty && es'.length != es.length then "" else s!"({", ".intercalate (turned "swapped: arguments" (es'.map xText))})") ++
      String.join (es.map fun
        | .obj "lambda" [(v, q)] => if is "dropped: a block" then "" else s!" \{ |{unless_ "dropped: a block's parameter" v ""}| {xText q} }"
        | _ => "")
  match e with
  | .id x | .cls x => x
  | .int n _ => toString n
  | .str s => quote s
  | .sym s => unless_ "dropped: a symbol's colon" ":" "" ++ s
  | .un o e =>
    let t := s!"{unless_ "dropped: a unary operator" o ""}{inner e}"
    if !(o == "-") || (e matches .int ..) then t else
    let i := inner e
    if !is "no parentheses: a number before what is negated" && i.front.isDigit then s!"-({i})" else t
  | .bin "&" a (.int n _) => s!"{inner a} & {unless_ "dropped: a mask's 0x" "0x" ""}{hex n}"
  | .bin o a b => if is "swapped: operands" then s!"{inner b} {o} {inner a}" else s!"{inner a} {o} {inner b}"
  | .cond q a b => if is "swapped: arms of a ternary" then s!"{inner q} ? {inner b} : {inner a}" else s!"{inner q} ? {inner a} : {inner b}"
  | .mem e f => s!"{inner e}{unless_ "wrong: a scope for a point" "." "::"}{f}"
  | .idx e i => s!"{inner e}[{xText i}]"
  | .arr es => s!"[{", ".intercalate (turned "swapped: an array's" (es.map xText))}]"
  | .dots e => s!"{unless_ "dropped: a splat" "*" ""}{inner e}"
  | .kw f e => if is "dropped: a keyword's name" then xText e else s!"{f}: {xText e}"
  | .isNull e => s!"{inner e}{unless_ "dropped: nil?" ".nil?" ""}"
  | .isA e cs _ => s!"{inner e}.{unless_ "wrong: instance_of for is_a" "is_a?" "instance_of?"}({", ".intercalate cs})"
  | .new c es => s!"{c}.{unless_ "wrong: another method for new" "new" "allocate"}({args es})"
  | .call (.id ".tap") (e :: es) => s!"{inner e}.tap{given es}"
  | .call (.id "&") es => s!"{unless_ "wrong: super for yield" "yield" "super"}({args es})"
  | .slice e i n => if is "swapped: start and length" then s!"{inner e}[{xText n}, {xText i}]" else s!"{inner e}[{xText i}, {xText n}]"
  | .obj "" fs => s!"\{ {", ".intercalate ((turned "swapped: a hash's" fs).map fun (f, e) => s!"{f}: {xText e}")} }"
  | .call f es => inner f ++ given es
  | _ => "?"
partial def inner (e : X) : String := if closed e || is "no parentheses: an operand" then xText e else s!"({xText e})"
end

def innerL (b : List String) : List String := b.map fun l => if l.isEmpty then l else unless_ "dropped: indentation" "  " "" ++ l
def endL : List String := if is "dropped: an end" then [] else ["end"]
mutual
partial def sLines : S → List String
  | .set x e => [s!"{x} = {xText e}"]
  | .ret e => [if is "dropped: a return" then xText e else s!"return {xText e}"]
  | .run e => [xText e]
  | .cont => [unless_ "wrong: break for next" "next" "break"]
  | .block b => b.flatMap sLines
  | .loop b => unless_ "wrong: if for while" "while true" "if true" :: innerL (b.flatMap sLines) ++ ["end"]
  | .ifS q a b =>
    let (a, b) := if is "swapped: branches" then (b, a) else (a, b)
    s!"if {xText q}" :: innerL (a.flatMap sLines) ++ orElse b
  | .switch e cs d =>
    let dflt : List String := match d.getD [] with
      | [] => ["end"]
      | b => if is "dropped: a default" then ["end"]
        else if is "wrong: elsif as a default" then orElse b
        else unless_ "dropped: a default's else" "else" "" :: innerL (b.flatMap sLines) ++ ["end"]
    s!"case {xText e}" :: ((turned "swapped: arms of a case" cs).flatMap fun (ls, _, b) =>
      s!"when {", ".intercalate ((without "dropped: a label" ls).map xText)}" :: innerL (b.flatMap sLines)) ++ dflt
  | _ => ["?"]
partial def orElse : List S → List String
  | [] => endL
  | [.ifS q a b] => if is "dropped: an elsif" then orElse b else unless_ "wrong: else if for elsif" s!"elsif {xText q}" s!"else if {xText q}" :: innerL (a.flatMap sLines) ++ orElse b
  | b => if is "dropped: else" then b.flatMap sLines ++ ["end"] else "else" :: innerL (b.flatMap sLines) ++ ["end"]
end

def comment (ls : List String) : List String := if is "dropped: comments" then [] else ls.map fun l => if l.isEmpty then "#" else s!"# {l}"
def sepL (ls : List (List String)) : List String := [unless_ "harmless: no lines between" "" "#"].intercalate (ls.filter (!·.isEmpty))
def classLines (c : RbClass) : List String :=
  comment c.doc ++ [s!"class {c.name}{unless_ "dropped: a base class" " < Rt::Record" ""}"] ++
    innerL (sepL ([(if is "dropped: include" then [] else c.of.toList.map (s!"include {·}"))] ++ if c.fields.isEmpty then [] else
    [[s!"attr_reader {", ".intercalate ((without "dropped: a reader" c.fields).map (":" ++ ·))}"],
      s!"def initialize({", ".intercalate (turned "swapped: parameters" c.fields)})" ::
        innerL ((c.fields.zip c.inits).map fun (f, e) => s!"{unless_ "dropped: the @ of an instance variable" "@" ""}{f} = {xText e}") ++ ["end"],
      if c.copies && !is "dropped: with" then "# A copy with other values for some fields." ::
        s!"def with({", ".intercalate (c.fields.map fun f => s!"{f}: {unless_ "dropped: a default of with" s!"@{f}" "nil"}")})" ::
        innerL [s!"{c.name}.new({", ".intercalate (turned "swapped: arguments of with" c.fields)})"] ++ ["end"] else []])) ++ ["end"]
def itemLines : RbItem → List String
  | .enum d n vs => comment (d ++ [s!"One of {", ".intercalate (vs.map (":" ++ ·))}."]) ++ [s!"module {n}"] ++
      innerL [s!"VALUES = [{", ".intercalate ((without "dropped: a value of an enum" vs).map (":" ++ ·))}]{unless_ "dropped: freeze" ".freeze" ""}"] ++ ["end"]
  | .cls c => classLines c
  | .union d n cs => comment (d ++ [s!"{n} is one of {", ".intercalate (cs.map (·.name))}."]) ++ [s!"module {n}"] ++
      innerL (sepL (cs.map classLines)) ++ ["end"]
def methodLines (doc : List String) (f : Fun) : List String :=
  comment doc ++ [s!"def {f.name}({", ".intercalate (turned "swapped: parameters" f.args)})"] ++ innerL (f.body.flatMap sLines) ++ ["end"]
def fileText (f : RbFile) : String :=
  let fns := f.fns.map fun (d, g) => methodLines d g
  let hidden := if f.hidden.isEmpty then [] else (if is "dropped: private" then [] else [["private"]]) ++ f.hidden.map (methodLines [])
  let body := sepL ([(if is "dropped: the constant Rt" then [] else ["Rt = Leanto::Rt"])] ++ f.items.map itemLines ++
    if fns.isEmpty && hidden.isEmpty then [] else
    if is "dropped: class << self" then fns ++ hidden else ["class << self" :: innerL (sepL (fns ++ hidden)) ++ ["end"]])
  "\n".intercalate (["# frozen_string_literal: true", "", "# Generated by leanto. Do not edit.", ""] ++
    (without "dropped: a require" (f.rt :: f.requires.map (·.2))).map (s!"require_relative {quote ·}") ++ [""] ++
    (turned "swapped: modules" f.modules).foldr (fun m b => s!"module {m}" :: innerL b ++ ["end"]) body ++ [""])

partial def rtLines : Leanto.Backend.Ruby.RtS → List String
  | .set x _ e => [s!"{x} = {xText e}"]
  | .unpack xs e => [s!"{match turned "swapped: unpacked names" xs with | [] => "*" | [x] => x ++ unless_ "dropped: the comma of one unpacked name" "," "" | xs => ", ".intercalate xs} = {xText e}"]
  | .push x e => [s!"{x} {unless_ "wrong: + for <<" "<<" "+"} {inner e}"]
  | .run e => [xText e]
  | .setAt x i e => [s!"{x}[{xText i}] = {xText e}"]
  | .setF x f e => [s!"{unless_ "dropped: the object of a field that is set" (x ++ ".") ""}{f} = {xText e}"]
  | .ret e => [s!"return {xText e}"]
  | .raise e _ => let t := xText e
    [if t.startsWith "{" && !is "no parentheses: a hash that is raised" then s!"raise({t})" else s!"raise {t}"]
  | .cont => ["next"]
  | .ifS q a b => s!"if {xText q}" :: block a ++ (if b.isEmpty || is "dropped: a runtime else" then [] else "else" :: block b) ++ ["end"]
  | .whileS q b => s!"while {xText q}" :: block b ++ ["end"]
  | .forS x e b => s!"{inner e}.{unless_ "wrong: map for each" "each" "map"} do |{x}|" :: block b ++ ["end"]
  | .tryS b cs h => "begin" :: block b ++ s!"rescue {", ".intercalate (without "dropped: an exception's class" cs)}" :: block h ++ ["end"]
where block (b : List Leanto.Backend.Ruby.RtS) : List String := innerL (b.flatMap rtLines)
def rtFnLines (f : RtFn) : List String :=
  comment f.doc ++ [s!"def {f.name}({", ".intercalate f.params})"] ++ innerL (f.body.flatMap rtLines) ++ ["end"]
def rtClassLines (c : RtClass) : List String :=
  let names (fs : List String) : String := ", ".intercalate (fs.map (":" ++ ·))
  comment c.doc ++ [s!"class {c.name}{match c.of with | some s => unless_ "dropped: a runtime base class" (" < " ++ s) "" | none => ""}"] ++
    innerL (sepL ([(without "dropped: a runtime include" c.includes).map (s!"include {·}")] ++
    (if c.accessors.isEmpty || is "dropped: accessors" then [] else [[s!"attr_accessor {names c.accessors}"]]) ++
    (if c.fields.isEmpty then [] else [[s!"attr_reader {names c.fields}"], s!"def initialize({", ".intercalate c.fields})" :: innerL (c.fields.map fun f => s!"@{f} = {f}") ++ ["end"]]) ++
    (if c.copies then [s!"def with({", ".intercalate (c.fields.map fun f => s!"{f}: @{f}")})" :: innerL [s!"{c.name}.new({", ".intercalate c.fields})"] ++ ["end"]] else []) ++
    c.fns.map rtFnLines ++ [if is "dropped: aliases" then [] else c.aliases.map fun (a, b) => if is "swapped: an alias" then s!"alias {b} {a}" else s!"alias {a} {b}"])) ++ ["end"]

def rtFileText : String := "\n".intercalate (["# frozen_string_literal: true", "", "# What generated Ruby calls. `rbop` (Leanto/Backend/Ruby/RbOps.lean) says what each function",
  "# does, and is proved equal to the operation of Leanto/Core/Core.lean.", "module Leanto", "  module Rt"] ++
  innerL (innerL (sepL (rtClasses'.map rtClassLines ++ ["class << self" :: innerL (sepL (rtFns.map rtFnLines)) ++ ["end"]]))) ++ ["  end", "end", ""])

def faults : List String := ["escape: quote", "escape: backslash", "escape: hash", "escape: newline", "escape: tab", "escape: delete",
  "escape: beyond ASCII", "escape: a number of a character", "dropped: a symbol's colon", "dropped: a unary operator",
  "no parentheses: a number before what is negated", "dropped: a mask's 0x", "swapped: operands", "swapped: arms of a ternary",
  "wrong: a scope for a point", "swapped: an array's", "dropped: a splat", "dropped: a keyword's name", "dropped: nil?",
  "wrong: instance_of for is_a", "wrong: another method for new", "wrong: super for yield", "swapped: start and length", "swapped: a hash's",
  "no parentheses: an operand", "swapped: arguments", "dropped: a block", "dropped: a block's parameter", "dropped: an end",
  "dropped: a return", "wrong: break for next", "wrong: if for while", "swapped: branches", "dropped: a default", "wrong: elsif as a default",
  "dropped: a default's else", "swapped: arms of a case", "dropped: a label", "dropped: an elsif", "wrong: else if for elsif",
  "dropped: else", "dropped: comments", "dropped: a base class", "dropped: include", "dropped: a reader", "swapped: parameters",
  "dropped: the @ of an instance variable", "dropped: with", "dropped: a default of with", "swapped: arguments of with",
  "dropped: a value of an enum", "dropped: freeze", "dropped: private", "dropped: the constant Rt", "dropped: class << self",
  "dropped: a require", "swapped: modules", "swapped: unpacked names", "dropped: the comma of one unpacked name", "wrong: + for <<",
  "dropped: the object of a field that is set", "no parentheses: a hash that is raised", "dropped: a runtime else", "wrong: map for each",
  "dropped: an exception's class", "dropped: a runtime base class", "dropped: a runtime include", "dropped: accessors",
  "dropped: aliases", "swapped: an alias"]

end PrinterTest.RubyFaulty
