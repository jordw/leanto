import Leanto.Backend.Python.PyReal
import Leanto.Backend.Python.PyPrint
import Leanto.Backend.Dyn.Text
/-!
# The theorem of each exported function, from Lean to the Python file

`proveFile` has the kernel compare the functions and classes of a generated file, as the tree that its text is printed from (PySyntax.lean), with
those that the proofs are about (PyHost.lean). The theorem `f.python.file` is then about that tree's, with those of rt.py (PyReal.lean). What is
left to the printer is that the text is the tree; its tests are for that (tests/printer/Python.lean).
-/
namespace Leanto.Backend.Python
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data freeName)
open Leanto.Backend.Tree Leanto.Backend.Text
open Leanto.Backend.Dyn (Cls)
open Leanto.Backend.Dyn.Text (Found)
open Check.Read (X S Fun mapX mapS)

/-- What a file is: its functions and classes, the names that it declares, and what isn't as gen writes it. -/
structure FileOf extends Dyn.Text.Part where
  names : List String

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
    lookAt at_ f cfg st w js pub deps
  return (thms, not)

end Leanto.Backend.Python
