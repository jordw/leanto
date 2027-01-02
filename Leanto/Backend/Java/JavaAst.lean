import Leanto.Backend.Letters
/-!
# Java, as a tree, and how it is written

`File` is a file of Java: of generated code, and the runtime (Rt.java). `File.text` writes it. An expression inside of another is in parentheses
unless nothing beside it could take a part of it (`E.closed`), whatever the operators: how tightly they bind is nowhere.
-/
namespace Leanto.Backend.Java.Ast

inductive Ty where
  /-- `int`, `a.b.C<as>` -/
  | app (c : String) (as : List Ty)
  | arr (t : Ty)
  /-- `T...`, of the last parameter -/
  | dots (t : Ty)
  /-- `?` -/
  | any
  /-- `? extends T` -/
  | sub (t : Ty)
  deriving Repr, Inhabited, BEq
@[match_pattern] abbrev Ty.name (c : String) : Ty := .app c []

inductive E where
  /-- a variable, a method of the file; `a.b.C.x`: a constant or a method of a class -/
  | id (x : String)
  /-- `5`, `5L` -/
  | int (n : Nat) (long : Bool := false)
  | chr (c : Char)
  | str (s : String)
  /-- `!` `-` `~` -/
  | un (o : String) (e : E)
  | bin (o : String) (a b : E)
  | cond (q a b : E)
  | call (f : E) (es : List E)
  | mem (e : E) (f : String)
  | idx (e i : E)
  /-- `new C(es)`, `new C<>(es)` -/
  | new (c : String) (diamond : Bool) (es : List E)
  /-- `new T[n]` -/
  | array (t : Ty) (n : E)
  /-- `T.class` -/
  | type (t : Ty)
  /-- `e instanceof T`, `e instanceof T y` -/
  | is (e : E) (t : Ty) (y : Option String)
  | cast (t : Ty) (e : E)
  | lambda (x : String) (e : E)
  deriving Repr, Inhabited, BEq

inductive Case where
  /-- an enum's constants -/
  | consts (cs : List String)
  | type (t : Ty) (y : String)
  deriving Repr, Inhabited, BEq

inductive S where
  | decl (x : String) (t : Ty) (e : Option E)
  /-- `l = e` -/
  | set (l e : E)
  | ret (e : E)
  | throw (e : E)
  | run (e : E)
  | cont
  | block (b : List S)
  | ifS (q : E) (a b : List S)
  | whileS (q : E) (b : List S)
  /-- `for (T x : e)` -/
  | forS (t : Ty) (x : String) (e : E) (b : List S)
  | switch (e : E) (cs : List (Case × List S)) (d : Option (List S))
  deriving Repr, Inhabited, BEq

structure Method where
  doc : List String := []
  notes : List String := []
  /-- `public static`, … -/
  mods : String
  generics : List String := []
  gives : Ty
  name : String
  params : List (String × Ty) := []
  body : List S
  deriving Repr, Inhabited, BEq
inductive Item where
  | field (doc : List String) (mods : String) (t : Ty) (x : String) (e : Option E)
  /-- without parameters, a record's that only checks -/
  | ctor (notes : List String) (mods name : String) (params : Option (List (String × Ty))) (body : List S)
  | method (m : Method)
  | enum (doc : List String) (name : String) (cs : List String)
  /-- `of`: the interfaces that it implements -/
  | record (doc : List String) (mods name : String) (generics : List String) (fs : List (String × Ty)) (of : List Ty) (has : List Item)
  /-- a sealed interface, and the records that are all of it -/
  | union (doc : List String) (name : String) (generics : List String) (has : List Item)
  | cls (doc : List String) (mods name : String) (generics : List String) (ext : Option Ty) (of : List Ty) (has : List Item)
  deriving Repr, Inhabited, BEq
structure File where
  /-- comments above all -/
  note : List String := []
  package : String
  imports : List String
  doc : List String := []
  name : String
  has : List Item
  deriving Repr, Inhabited, BEq

/-! ## Writing -/

def commas (xs : List String) : String := ", ".intercalate xs
def angles (xs : List String) : String := if xs.isEmpty then "" else s!"<{commas xs}>"
partial def Ty.text : Ty → String
  | .app c as => c ++ angles (as.map Ty.text)
  | .arr t => t.text ++ "[]"
  | .dots t => t.text ++ "..."
  | .any => "?"
  | .sub t => "? extends " ++ t.text

/-- What an array is of in the end, and the brackets that say how deep. -/
def Ty.element : Ty → Ty × String
  | .arr t => let (u, more) := t.element; (u, more ++ "[]")
  | t => (t, "")

/-- A character of a literal: as it is from a space to `~`, and else by its UTF-16 units. -/
def charText (quote c : Char) : String :=
  let n := c.toNat
  let unit (n : Nat) : String := let h := String.ofList (Nat.toDigits 16 n); "\\u" ++ "".pushn '0' (4 - h.length) ++ h
  if c == quote || c == '\\' then "\\" ++ c.toString else if c == '\n' then "\\n" else if c == '\r' then "\\r" else if c == '\t' then "\\t"
  else if 32 ≤ n && n < 127 then c.toString else if n < 0x10000 then unit n
  else unit (0xD800 + (n - 0x10000) / 0x400) ++ unit (0xDC00 + (n - 0x10000) % 0x400)
def strText (s : String) : String := "\"" ++ String.join (s.toList.map (charText '"')) ++ "\""
/-- A `long` whose first bit is set has no decimal. -/
def intText (n : Nat) (long : Bool) : String :=
  if !long then toString n else if n < 2 ^ 63 then s!"{n}L" else "0x" ++ String.ofList (Nat.toDigits 16 n) ++ "L"

/-- Whether nothing beside `e` can take a part of it. (After `new T[n]` a `[` would be of the type.) -/
def E.closed : E → Bool
  | .un .. | .bin .. | .cond .. | .is .. | .cast .. | .lambda .. | .array .. => false
  | _ => true
mutual
partial def E.text (e : E) : String :=
  let args (es : List E) : String := commas (es.map E.text)
  match e with
  | .id x => x
  | .int n long => intText n long
  | .chr c => s!"'{charText '\'' c}'"
  | .str s => strText s
  | .un o e => o ++ e.inner
  | .bin o a b => s!"{a.inner} {o} {b.inner}"
  | .cond q a b => s!"{q.inner} ? {a.inner} : {b.inner}"
  | .call f es => s!"{f.inner}({args es})"
  | .mem e f => s!"{e.head}.{f}"
  | .idx e i => s!"{e.head}[{i.text}]"
  | .new c diamond es => s!"new {c}{if diamond then "<>" else ""}({args es})"
  -- (of an array of arrays the size is in the first brackets: `new int[n][]`)
  | .array t n => let (u, more) := t.element; s!"new {u.text}[{n.text}]{more}"
  | .type t => t.text ++ ".class"
  | .is e t y => s!"{e.inner} instanceof {t.text}{match y with | some y => " " ++ y | none => ""}"
  | .cast t e => s!"({t.text}) {e.inner}"
  | .lambda x e => s!"{x} -> {e.inner}"
partial def E.inner (e : E) : String := if e.closed then e.text else s!"({e.text})"
/-- Before `.f` or `[i]`: `5.f` begins with the number `5.`, and of `-5[i]` javac makes `(-5)[i]`. -/
partial def E.head (e : E) : String := match e with | .int .. => s!"({e.text})" | e => e.inner
end

def inner (b : List String) : List String := b.map fun l => if l.isEmpty then l else "  " ++ l
partial def S.lines (s : S) : List String :=
  let body (b : List S) : List String := inner (b.flatMap S.lines)
  match s with
  | .decl x t e => [s!"{t.text} {x}{match e with | some e => " = " ++ e.text | none => ""};"]
  | .set l e => [s!"{l.text} = {e.text};"]
  | .ret e => [s!"return {e.text};"]
  | .throw e => [s!"throw {e.text};"]
  | .run e => [s!"{e.text};"]
  | .cont => ["continue;"]
  | .block b => ["{"] ++ body b ++ ["}"]
  | .ifS q a b =>
    [s!"if ({q.text}) \{"] ++ body a ++ match b with
      | [] => ["}"]
      | [s@(.ifS ..)] => match s.lines with | l :: ls => ("} else " ++ l) :: ls | [] => []
      | b => ["} else {"] ++ body b ++ ["}"]
  | .whileS q b => [s!"while ({q.text}) \{"] ++ body b ++ ["}"]
  | .forS t x e b => [s!"for ({t.text} {x} : {e.text}) \{"] ++ body b ++ ["}"]
  | .switch e cs d =>
    let case (head : String) (b : List S) : List String := [s!"{head} -> \{"] ++ body b ++ ["}"]
    [s!"switch ({e.text}) \{"] ++ inner (cs.flatMap (fun (c, b) => case (match c with | .consts cs => s!"case {commas cs}" | .type t y => s!"case {t.text} {y}") b) ++
      (match d with | some d => case "default" d | none => [])) ++ ["}"]

/-- A comment. Java reads `\u` in one too, and `*/` ends it. -/
def docLines (ls : List String) : List String :=
  match ls.map fun l => (l.replace "\\" "&#92;").replace "*/" "*&#47;" with
  | [] => []
  | [l] => [s!"/** {l} */"]
  | ls => ["/**"] ++ ls.map (fun l => if l.isEmpty then " *" else " * " ++ l) ++ [" */"]
def paramsText (ps : List (String × Ty)) : String := commas (ps.map fun (x, t) => s!"{t.text} {x}")
def Method.lines (m : Method) : List String :=
  docLines m.doc ++ m.notes ++ [s!"{m.mods}{if m.generics.isEmpty then "" else " " ++ angles m.generics} {m.gives.text} {m.name}({paramsText m.params}) \{"] ++ inner (m.body.flatMap S.lines) ++ ["}"]
partial def Item.lines (i : Item) : List String :=
  let has (is : List Item) : List String := inner ([""].intercalate (is.map Item.lines)) ++ ["}"]
  let types (w : String) (ts : List Ty) : String := if ts.isEmpty then "" else s!" {w} {commas (ts.map Ty.text)}"
  match i with
  | .field doc mods t x e => docLines doc ++ [s!"{mods} {t.text} {x}{match e with | some e => " = " ++ e.text | none => ""};"]
  | .ctor notes mods n ps b =>
    let head := s!"{mods} {n}{match ps with | some ps => s!"({paramsText ps})" | none => ""}"
    notes ++ if b.isEmpty then [head ++ " {}"] else [head ++ " {"] ++ inner (b.flatMap S.lines) ++ ["}"]
  | .method m => m.lines
  | .enum doc n cs => docLines doc ++ [s!"public enum {n} \{ {commas cs} }"]
  | .record doc mods n gs fs of is =>
    let head := s!"{mods} {n}{angles gs}({paramsText fs}){types "implements" of}"
    docLines doc ++ if is.isEmpty then [head ++ " {}"] else [head ++ " {"] ++ has is
  | .union doc n gs is => docLines doc ++ [s!"public sealed interface {n}{angles gs} \{"] ++ has is
  | .cls doc mods n gs ext of is => docLines doc ++ [s!"{mods} {n}{angles gs}{types "extends" ext.toList}{types "implements" of} \{"] ++ has is
def File.text (f : File) : String :=
  "\n".intercalate (f.note.map ("// " ++ ·) ++ [s!"package {f.package};", ""] ++ f.imports.map (s!"import {·};") ++ (if f.imports.isEmpty then [] else [""]) ++
    (Item.cls f.doc "public final class" f.name [] none [] f.has).lines ++ [""])

/-! ## What it names -/

partial def Ty.paths : Ty → List String
  | .app c as => c :: as.flatMap Ty.paths | .arr t | .dots t | .sub t => t.paths | .any => []
partial def E.paths : E → List String
  | .id x => [x] | .int .. | .chr _ | .str _ => []
  | .un _ e | .mem e _ | .lambda _ e => e.paths
  | .bin _ a b | .idx a b => a.paths ++ b.paths
  | .cond q a b => q.paths ++ a.paths ++ b.paths
  | .call f es => f.paths ++ es.flatMap E.paths
  | .new c _ es => c :: es.flatMap E.paths
  | .type t => t.paths
  | .array t e | .is e t _ | .cast t e => t.paths ++ e.paths
partial def S.paths : S → List String
  | .decl _ t e => t.paths ++ e.toList.flatMap E.paths
  | .set l e => l.paths ++ e.paths
  | .ret e | .throw e | .run e => e.paths
  | .cont => []
  | .block b => b.flatMap S.paths
  | .ifS q a b => q.paths ++ (a ++ b).flatMap S.paths
  | .whileS q b => q.paths ++ b.flatMap S.paths
  | .forS t _ e b => t.paths ++ e.paths ++ b.flatMap S.paths
  | .switch e cs d => e.paths ++ cs.flatMap (fun (c, b) => (match c with | .type t _ => t.paths | .consts _ => []) ++ b.flatMap S.paths) ++ (d.getD []).flatMap S.paths
partial def Item.paths : Item → List String
  | .field _ _ t _ e => t.paths ++ e.toList.flatMap E.paths
  | .ctor _ _ _ ps b => (ps.getD []).flatMap (·.2.paths) ++ b.flatMap S.paths
  | .method m => m.gives.paths ++ m.params.flatMap (·.2.paths) ++ m.body.flatMap S.paths
  | .enum .. => []
  | .record _ _ _ _ fs of is => fs.flatMap (·.2.paths) ++ of.flatMap Ty.paths ++ is.flatMap Item.paths
  | .union _ _ _ is => is.flatMap Item.paths
  | .cls _ _ _ _ ext of is => (ext.toList ++ of).flatMap Ty.paths ++ is.flatMap Item.paths
/-- The classes of other files that it can name: what a longer name begins with. -/
def File.classes (f : File) : List String :=
  ((f.has.flatMap Item.paths).filter (·.contains '.')).eraseDups.flatMap (fun p =>
    let ws := p.splitOn "."
    (List.range ws.length).filterMap fun i => if i == 0 then none else some (".".intercalate (ws.take i))) |>.eraseDups

/-! ## What can be written -/

def keywords : List String :=
  ["abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class", "const", "continue", "default", "do", "double", "else", "enum",
   "extends", "final", "finally", "float", "for", "goto", "if", "implements", "import", "instanceof", "int", "interface", "long", "native", "new", "package",
   "private", "protected", "public", "return", "short", "static", "strictfp", "super", "switch", "synchronized", "this", "throw", "throws", "transient",
   "try", "void", "volatile", "while", "true", "false", "null", "_", "var", "yield", "record"]
def isWord (x : String) : Bool := match x.toList with
  | c :: cs => (c.isAlpha || c == '_' || letter c) && cs.all (fun c => c.isAlphanum || c == '_' || letter c) | [] => false
def isName (x : String) : Bool := isWord x && !keywords.contains x
/-- A class's: no word of Java's for declaring one. -/
def isClass (x : String) : Bool := isName x && !["permits", "sealed"].contains x
def isPath (c : String) : Bool := (c.splitOn ".").all isName
/-- A class that is used: its own name, the last, is one that a class can have. -/
def isType (c : String) : Bool := isPath c && ((c.splitOn ".").getLast?.any isClass)

def primitives : List String := ["long", "int", "boolean", "char"]
def isPrimitive : Ty → Bool | .app c [] => primitives.contains c | _ => false
mutual
/-- A type of a value: not `?`, `? extends T` or `T...`, which can only be where `oddArg` and `oddLast` are asked. -/
partial def oddT : Ty → List String
  | .app c as => (if isType c || (as.isEmpty && primitives.contains c) then [] else [s!"the type {c}"]) ++ as.flatMap oddArg
  | .arr t => oddT t
  | t => [s!"{t.text} where a type of a value is"]
/-- A type that is no primitive. -/
partial def oddRef (t : Ty) : List String := (if isPrimitive t then [s!"{t.text}, a primitive, where a class is"] else []) ++ oddT t
partial def oddArg : Ty → List String
  | .any => []
  | .sub t => oddRef t
  | t => oddRef t
end
/-- A class or an interface: what is extended or implemented. -/
def oddClass (t : Ty) : List String := (if t matches .app .. then [] else [s!"{t.text} where a class is"]) ++ oddRef t
def generic : Ty → Bool | .app _ as => !as.isEmpty | .arr t => generic t | _ => false
/-- The type of a pattern of a `case`: javac takes `C<T>[] y` for no pattern. -/
def oddPattern (t : Ty) : List String := (if t matches .arr _ && generic t then [s!"a case of {t.text}"] else []) ++ oddRef t
/-- Names that are values, and can't be assigned to or called. -/
def literalNames : List String := ["true", "false", "null", "this"]
mutual
partial def oddE : E → List String
  | .id x => if isPath x || literalNames.contains x then [] else [s!"the name {x}"]
  | .int n long => if n < (if long then 2 ^ 64 else 2 ^ 31) then [] else [s!"the number {n}"]
  | .chr c => if c.toNat < 0x10000 then [] else ["a character"]
  | .str _ => []
  | .un o e => (if ["!", "-", "~"].contains o then [] else [o]) ++ oddE e
  | .bin o a b => (if ["||", "&&", "^", "&", "==", "!=", "<", "<=", ">", ">=", ">>>", "+", "-", "*", "/", "%"].contains o then [] else [o]) ++ oddE a ++ oddE b
  | .cond q a b => oddE q ++ oddE a ++ oddE b
  | .call f es => (match f with | .id x => if literalNames.contains x then ["a call"] else [] | .mem .. => [] | _ => ["a call"]) ++ oddE f ++ es.flatMap oddE
  | .mem e f => (if isName f then [] else [s!"the name {f}"]) ++ oddE e
  | .idx e i => oddE e ++ oddE i
  | .new c _ es => (if isType c then [] else [s!"new {c}"]) ++ es.flatMap oddE
  | .array t n => oddT t ++ oddE n
  | .type t => (if generic t then [s!"the class of {t.text}"] else []) ++ oddT t
  | .is e t y => oddE e ++ oddRef t ++ (y.toList.filter (!isName ·))
  | .cast t e => oddT t ++ oddE e
  | .lambda x e => (if isName x then [] else [x]) ++ oddE e
end
partial def oddS : S → List String
  | .decl x t e => (if isName x then [] else [x]) ++ oddT t ++ e.toList.flatMap oddE
  | .set l e => (match l with | .id x => if literalNames.contains x then ["="] else [] | .mem .. | .idx .. => [] | _ => ["="]) ++ oddE l ++ oddE e
  | .ret e | .throw e => oddE e
  | .run e => (if e matches .call .. then [] else ["a statement"]) ++ oddE e
  | .cont => []
  | .block b => b.flatMap oddS
  | .ifS q a b => oddE q ++ (a ++ b).flatMap oddS
  | .whileS q b => oddE q ++ b.flatMap oddS
  | .forS t x e b => oddS (.decl x t (some e)) ++ b.flatMap oddS
  | .switch e cs d => oddE e ++ cs.flatMap (fun (c, b) => (match c with | .consts cs => cs.filter (!isName ·) ++ (if cs.isEmpty then ["case"] else []) | .type t y => oddPattern t ++ [y].filter (!isName ·)) ++ b.flatMap oddS) ++
      (d.getD []).flatMap oddS
/-- Parameters, or a record's components: only the last can be `T...`. -/
def oddFields (ps : List (String × Ty)) : List String :=
  let undotted : Ty → Ty | .dots t => t | t => t
  (ps.map (·.1)).filter (!isName ·) ++ ps.dropLast.flatMap (oddT ·.2) ++ ps.getLast?.toList.flatMap (oddT <| undotted ·.2)
def oddDoc (ls : List String) : List String := if ls.any (·.any fun c => c.toNat < 32 || c.toNat == 127) then ["a comment's line"] else []
/-- The modifiers of a declaration, and after them the word of its kind, if it has one here. -/
def oddMods (mods : String) (kind : Option String := none) : List String :=
  let ws := (mods.splitOn " ").filter (!·.isEmpty)
  let (ws, ok) := match kind with | some k => (ws.dropLast, ws.getLast? == some k) | none => (ws, true)
  if ok && ws.all ["public", "private", "static", "final"].contains && ws.eraseDups == ws && !(ws.contains "public" && ws.contains "private") then [] else [s!"the modifiers {mods}"]
/-- The annotations that there are. -/
def annotations : List String := ["@Override", "@SafeVarargs", "@SuppressWarnings(\"unchecked\")", "@SuppressWarnings(\"varargs\")"]
def oddNotes (ns : List String) : List String := ns.filter (!annotations.contains ·)
def Method.odd (m : Method) : List String :=
  oddDoc m.doc ++ oddNotes m.notes ++ oddMods m.mods ++ (m.name :: m.generics).filter (!isName ·) ++ oddT m.gives ++ oddFields m.params ++ m.body.flatMap oddS
/-- `of`: the class that it is in, and whether that is a record. -/
partial def Item.odd (of_ : String × Bool) : Item → List String
  | .field doc mods t x e => oddDoc doc ++ oddMods mods ++ oddS (.decl x t e)
  | .ctor notes mods n ps b =>
    -- (a constructor is called as its class is; only a record has one without parameters)
    (if n == of_.1 && (ps.isSome || of_.2) then [] else [s!"the constructor {n}"]) ++ oddNotes notes ++ oddMods mods ++ oddFields (ps.getD []) ++ b.flatMap oddS
  | .method m => m.odd
  | .enum doc n cs => oddDoc doc ++ [n].filter (!isClass ·) ++ cs.filter (!isName ·)
  | .record doc mods n gs fs of is => oddDoc doc ++ oddMods mods "record" ++ (n :: gs).filter (!isClass ·) ++ oddFields fs ++ of.flatMap oddClass ++ is.flatMap (Item.odd (n, true))
  | .union doc n gs is => oddDoc doc ++ (n :: gs).filter (!isClass ·) ++ is.flatMap (Item.odd (n, false))
  | .cls doc mods n gs ext of is => oddDoc doc ++ oddMods mods "class" ++ (n :: gs).filter (!isClass ·) ++ (ext.toList ++ of).flatMap oddClass ++ is.flatMap (Item.odd (n, false))
/-- What keeps the file from being written. -/
def File.odd (f : File) : List String :=
  oddDoc f.doc ++ oddDoc f.note ++ (if (f.note.any (·.contains '\\')) then ["a comment"] else []) ++ ([f.package] ++ f.imports).filter (!isPath ·) ++ [f.name].filter (!isClass ·) ++ f.has.flatMap (Item.odd (f.name, false))

end Leanto.Backend.Java.Ast
