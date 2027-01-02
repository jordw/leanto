import Leanto.Backend.Python.PyReal
import Leanto.Backend.Python.PyPrint
import Leanto.Backend.Python.PyRead
import Leanto.Backend.Dyn.Text
/-!
# The theorem of each exported function, from Lean to the Python file

`proveFile` has the kernel compare the functions and classes of a generated file, as the tree that its text is printed from (PySyntax.lean), with
those that the proofs are about (PyHost.lean). The theorem `f.python.file` is then about that tree's, with those of rt.py (PyReal.lean). What is
left to the printer is that the text is the tree; the text is read back too, and has to be the same (`misread`).
-/
namespace Leanto.Backend.Python
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data freeName)
open Leanto.Backend.Tree Leanto.Backend.Text
open Leanto.Backend.Dyn (Cls)
open Leanto.Backend.Dyn.Text (Found)
open Check.Read (X S Fun Tok Word mapX mapS)

/-! ## What the text of a file is made of -/

inductive Part where
  | function (text : String)
  | class_ (text : String)
  /-- the name that the file has for a module, and the module as it names it -/
  | import_ (alias path : String)
  /-- a type, which Python doesn't look at -/
  | name (n : String)
  /-- anything else, which is code outside of a function -/
  | stray (line : String)
/-- `from a.b import c as d`. -/
def importOf (l : String) : Part := match l.splitOn " " with
  | ["from", p, "import", "rt"] => .import_ "rt" p
  | ["from", p, "import", x, "as", y] => if (nameOf x ++ " " ++ nameOf y) == x ++ " " ++ y && !x.isEmpty && !y.isEmpty then .import_ y (if p.endsWith "." then p ++ x else p ++ "." ++ x) else .stray l
  | _ => .stray l
/-- `text` without the string that says what a function does, which is the first line in it. -/
def noDoc (text : String) : String :=
  let ls := text.splitOn "\n"
  match ls.findIdx? fun l => l.endsWith ":" && !l.startsWith "    " with
  | none => text
  | some i => match ls.drop (i + 1) with
    | d :: ds => if d.startsWith "    \"\"\"" then
        let rec go : List Char → Option (List Char)
          | '\\' :: _ :: r => go r
          | '"' :: '"' :: '"' :: r => some r
          | _ :: r => go r
          | [] => none
        match go (("\n".intercalate (d :: ds)).toList.drop 7) with
        -- (what follows is as far in)
        | some ('\n' :: r) => match r.dropWhile (· == '\n') with
          | ' ' :: ' ' :: ' ' :: ' ' :: c :: _ => if c == ' ' then text else "\n".intercalate (ls.take (i + 1) ++ [String.ofList r])
          | _ => text
        | _ => text
      else text
    | [] => text
/-- The parts, in order. gen writes each at the start of a line, and what is in it further in; `)` ends the parameters. -/
partial def parts (text : String) : List Part :=
  let rec go : List String → List Part
    | [] => []
    | l :: ls =>
      let more := ls.takeWhile fun l => l.isEmpty || l.startsWith " " || l.startsWith ")"
      let whole := "\n".intercalate (l :: more)
      -- (a carriage return ends a line in Python, and is in no line that gen writes)
      if l.contains '\r' || l.contains '\x0c' then .stray l :: go ls
      else if l.isEmpty || l.startsWith "#" then go ls
      else if ["from __future__ import annotations", "import collections.abc", "from typing import Literal"].contains l then go ls
      else if l.startsWith "from " then importOf l :: go ls
      else if l == "@rt.record" then match ls with
        | c :: ls => if c.startsWith "class " then
            let more := ls.takeWhile fun l => l.isEmpty || l.startsWith " "
            .class_ ("\n".intercalate (c :: more)) :: go (ls.drop more.length)
          else .stray l :: go (c :: ls)
        | [] => [.stray l]
      else if l.startsWith "def " then .function (noDoc whole) :: go (ls.drop more.length)
      else if l.startsWith "type " then
        -- (nothing asks for what it is)
        (match Check.Read.run Read.lang Read.alias l with | .ok n => .name n | .error _ => .stray l) :: go ls
      else if l == "__all__ = [" then
        let names := ls.takeWhile (· != "]")
        (if names.all fun n => n == s!"    \"{nameOf (n.drop 5).toString}\"," then [] else [.stray l]) ++ go (ls.drop (names.length + 1))
      else if l.startsWith "__all__ = [" && l.endsWith "]" && ((((l.drop 11).dropEnd 1).toString).splitOn ", ").all fun n => n.isEmpty || n == s!"\"{nameOf (n.drop 1).toString}\"" then go ls
      else .stray l :: go ls
  go (text.splitOn "\n")

/-- What a file is, whose path is `path` (none: the file that is proved): its functions and classes, the names that it declares, and
what isn't as gen writes it. `runtime`: how it names the package that has rt.py; `files`: the paths of the others, as it names them. -/
structure FileOf extends Dyn.Text.Part where
  names : List String
def readFile (path runtime : String) (files : List (String × String)) (text : String) : FileOf :=
  let ps := parts text
  let imports := ps.filterMap fun | .import_ a p => some (a, p) | _ => none
  let badImports := imports.filterMap fun (a, p) =>
    if a == "rt" then (if p == runtime then none else some s!"import {a} {p}") else if (files.lookup p).isSome then none else some s!"import {a} {p}"
  let aliases := imports.filterMap fun (a, p) => if a == "rt" then none else (files.lookup p).map (a, ·)
  let read {α} (r : Check.Read.R α) (t : String) : Except String α := do
    let toks ← Check.Read.words Read.lang #[] true true 0 t.toList
    if let some w := toks.findSome? fun t => match t.w with | .word w => if w.all keptChar then none else some w | _ => none then throw s!"the name {w}, which Python may take for another"
    r.run' { toks := (join aliases .eof toks.toList).toArray }
  let title (t : String) := (t.splitOn "\n").headD ""
  let fns := ps.filterMap fun | .function t => some (title t, read Read.fn t) | _ => none
  let cls := ps.filterMap fun | .class_ t => some (title t, read Read.cls t) | _ => none
  let unread := (fns.filterMap fun | (t, .error e) => some s!"{t}: {e}" | _ => none) ++ cls.filterMap fun | (t, .error e) => some s!"{t}: {e}" | _ => none
  let fns := fns.filterMap (·.2.toOption); let cls := cls.filterMap (·.2.toOption)
  let names := fns.map (·.name) ++ cls.map (·.name) ++ ps.filterMap fun | .name n => some n | _ => none
  let g (x : String) : String := if names.contains x then pathed path x else x
  -- a class that is asked for by its name
  let e : X → X := mapX (fun | .call (.id "rt.bad_types") [x, .id c] => .call (.id "rt.bad_types") [x, .str c] | e => e) ∘ renameX g
  let taken := names ++ imports.map (·.1) ++ ["type"] ++ reserved
  let (ok, no) := fns.partition fun f => !(f.params.map (·.1) ++ declaredIn f.body).any taken.contains
  -- (a name that starts with two is another in a class)
  let noCls := cls.filter fun c => c.params.any fun f => f.startsWith "__" || reserved.contains f || f == "self"
  { fns := ok.map fun f => { f with name := pathed path f.name, body := f.body.map (mapS e) }
    classes := cls.map fun c => { c with name := pathed path c.name, checks := c.checks.map (mapS e) }, names := names.map (pathed path)
    not := unread ++ no.map (·.name) ++ noCls.map (·.name) ++ badImports ++ twice (imports.map (·.1)) ++ twice names ++ (names ++ aliases.map (·.1)).filter (fun n => n == "type" || reserved.contains n) ++
      (((text.splitOn "\n").take 2).filter fun l => (l.splitOn "coding").length > 1) ++ ps.filterMap fun | .stray l => some l | _ => none }

/-! ## The program that it is compared with -/

/-- A file that it imports: how a file with this path names it, and how it names rt.py's package. `at_`: the path of the file that is
proved; a path is a module's names with points between them. -/
def relative (from_ to : String) : String :=
  let a := from_.splitOn "."; let b := to.splitOn "."
  let common := ((a.dropLast.zip b.dropLast).takeWhile fun p => p.1 == p.2).length
  "".pushn '.' (a.length - common) ++ ".".intercalate (b.drop common)
def runtimeOf (path : String) : String := "".pushn '.' (path.splitOn ".").length

/-- The names that no variable of a file has. -/
def usedIn (w : Check.World) (pub : List (String × String)) : List String := reserved ++ w.used ++ w.fns.map (·.2) ++ pub.map (·.2)
/-- What the shared part of the proof (Dyn/Text.lean) is given. -/
def ofText : Dyn.Text.Language where
  code := `python
  lang := ``pyLang
  hold := ``Model.pyHold
  wr := (Tree.wr, ``Tree.wr)
  how := (Tree.how, ``Tree.how)
  name := wanted
  badArg := (Tree.badArg, mkApp (mkConst ``Tree.badArg))
  taken := (Tree.taken, ``Tree.taken)
  rtClasses := Tree.rtClasses
  classOk := fun W cs _ f fs => Tree.classOk W cs f fs
  word := id
  usedIn
  holds := ``Tree.holds
  textOk := ``Tree.text_ok
  wrappedOk := ``Tree.wrapped_ok
  realOk := ``Real.real_ok

/-- What the file `f` is, whose path is `path` (none: the file that is proved): its functions and classes, by their names here, and what keeps it
from being what gen writes. `runtime`: how it names the package that has rt.py; `files`: the paths of the others, as it names them. And how
what it names is named here. -/
def partOf (path runtime : String) (files : List (String × String)) (f : PyFile) : FileOf × (String → String) :=
  let pathOf (p m : String) : String := if p.endsWith "." then p ++ m else p ++ "." ++ m
  let aliases := f.imports.filterMap fun (g, p, m) => (files.lookup (pathOf p m)).map (g, ·)
  let names := f.names
  let g (x : String) : String := if names.contains x then pathed path x else match x.splitOn "." with
    | [a, y] => match aliases.lookup a with | some p => pathed p y | none => x
    | _ => x
  -- a class that is asked for by its name
  let e : X → X := mapX (fun | .call (.id "rt.bad_types") [x, .id c] => .call (.id "rt.bad_types") [x, .str c] | e => e) ∘ renameX g
  let taken := names ++ f.imports.map (·.1) ++ ["type"] ++ reserved
  let fns := f.functions
  ({ fns := fns.map fun h => { h with name := pathed path h.name, body := h.body.map (mapS e) }
     classes := f.classes.map fun (n, fs, cs) => { name := pathed path n, params := fs, inits := fs.map fun f => (f, .id f), checks := cs.map (mapS e) }
     names := names.map (pathed path)
     not := f.odd ++ (if f.rt == runtime then [] else [s!"the runtime in {f.rt}"]) ++
       (f.imports.filterMap fun (g, p, m) => if (files.lookup (pathOf p m)).isSome then none else some s!"import {g} {p}") ++
       ((fns.filter fun h => (h.params.map (·.1) ++ declaredIn h.body).any taken.contains).map (·.name)) ++
       ((f.classes.flatMap (·.2.1)).filter reserved.contains) ++ (names ++ f.imports.map (·.1)).filter reserved.contains }, g)

/-- `pub`: the names under which the exported functions are called. -/
def lookAt (at_ : String) (f : PyFile) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) (deps : List Dep := []) : Found :=
  let all := allOf deps
  let files (p : String) := all.map fun d => (relative p d.path, d.path)
  let (main, here) := partOf "" (runtimeOf at_) (files at_) f
  let theirs := all.map fun d => (d.path, match d.source with
    | .py f => (partOf d.path (runtimeOf d.path) (files d.path) f).1
    | _ => { names := [], not := [s!"{d.path}, which is no tree"] })
  Dyn.Text.lookAt ofText { main := main.toPart, theirs := theirs.map fun (p, f) => (p, f.toPart), called := pathed, type := fun d => { d with base := here d.base } }
    cfg st { w with variant := Ruby.constant } js pub deps

/-- What of the text of `f`, whose path is `at_`, doesn't read as `f`. -/
def misread (at_ : String) (f : PyFile) (deps : List Dep) : List String :=
  let files := (allOf deps).map fun d => (relative at_ d.path, d.path)
  let (a, _) := partOf "" (runtimeOf at_) files f
  let b := readFile "" (runtimeOf at_) files f.text
  let same (f g : List S) : Bool := Check.Read.oneSs (Dyn.Tree.bareS f) (Dyn.Tree.bareS g)
  b.not ++ (if a.fns.length == b.fns.length && a.classes.length == b.classes.length && a.names.all b.names.contains then [] else ["the functions and classes"]) ++
    ((a.fns.zip b.fns).filterMap fun (g, h) => if g.name == h.name && g.args == h.args && same g.body h.body then none else some s!"{g.name}, as it is read") ++
    (a.classes.zip b.classes).filterMap fun (c, d) => if c.name == d.name && c.params == d.params && same c.checks d.checks then none else some s!"{c.name}, as it is read"

/-- What the printer was given. -/
def worldOf (st : St) (roots : List Name) (L : Links := {}) : MetaM (Option Check.World) := do
  let seen ← IO.mkRef (none : Option Check.World)
  discard <| moduleText st roots "." (look := fun w _ _ _ => seen.set (some w)) (L := L)
  seen.get
/-- Proves the theorems of the roots, about the file's functions: their names, and what of the file is not as the proofs say. `at_`: the
file's path, with points. -/
def proveFile (f : PyFile) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (pub : List (String × String)) (key : Name := .anonymous) (deps : List Dep := []) (at_ : String := "p") (look := false)
    (L : Links := {}) : MetaM (List Name × List String) := do
  let (thms, not) ← Dyn.Text.prove (compareOnly := look) ofText cfg base key st roots pub (worldOf st pubRoots L) fun w js =>
    let found := lookAt at_ f cfg st w js pub deps
    { found with not := found.not ++ misread at_ f deps }
  return (thms, not)

end Leanto.Backend.Python
