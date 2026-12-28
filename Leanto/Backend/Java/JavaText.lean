import Leanto.Backend.Java.JavaFile
/-!
# The theorem of each exported function, from Lean to the Java file

`proveText` reads the text of a generated file and has the kernel compare its methods and records with those that the proofs are
about (JavaHost.lean). The theorem `f.java.file` is then about the methods and records that the text means (JavaFile.lean), with
Rt.java's as they are in it (JavaReal.lean).
-/
namespace Leanto.Backend.Java
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data freeName)
open Leanto.Backend.Tree Leanto.Backend.Text
open Leanto.Backend.Dyn (Cls)
open Leanto.Backend.Dyn.Text (Found)
open Check.Read (X S Fun Tok Word)

/-! ## The program that a file is compared with -/

/-- The names that no variable of a file has. -/
def usedIn (w : Check.World) (pub : List (String × String)) : List String := notVars (w.fns.map (·.2) ++ pub.map (·.2))
/-- What the shared part of the proof (Dyn/Text.lean) is given. -/
def ofText : Dyn.Text.Language where
  code := `java
  lang := ``javaLang
  hold := ``Model.javaHold
  wr := (Tree.wr, ``Tree.wr)
  how := (Tree.how, ``Tree.how)
  name := safe
  badArg := ((Tree.badArg · Data.inside true), fun W => mkApp3 (mkConst ``Tree.badArg) W (mkConst ``Data.inside) (mkConst ``Bool.true))
  taken := (Tree.taken, ``Tree.taken)
  rtClasses := Tree.rtClasses
  classOk := Tree.classOk
  word := constant
  usedIn
  holds := ``Tree.holds
  textOk := ``Tree.text_ok
  wrappedOk := ``Tree.wrapped_ok
  realOk := ``Real.real_ok
/-- `pub`: the names under which the exported functions are called. `at_`: the file's class, with its package. -/
def lookAt (at_ text : String) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) (deps : List Dep := []) : Found :=
  let parse (path text : String) : Except String Read.Parts := do
    let p ← File.parse text
    if p.path == path then return p else throw s!"{p.path}, not {path}"
  match (do
    let main ← parse at_ text
    let theirs ← (allOf deps).mapM fun d => do return (d.path, (⟨d.path, ← parse d.path d.text⟩ : File.At))
    return (main, theirs) : Except String _) with
  | .error e => { world := w, not := [e] }
  | .ok (parts, theirs) =>
  let main := File.read ⟨"", parts⟩ (theirs.map (·.2))
  let read := theirs.map fun (p, f) => (p, File.read f (⟨"", parts⟩ :: (theirs.filter (·.1 != p)).map (·.2)))
  let type (d : Data) :=
    -- (a record of an interface has its types by the file's class)
    let d := if d.base.startsWith (parts.outer ++ ".") then { d with base := (d.base.drop (parts.outer.length + 1)).toString } else d
    if let some (p, n) := calledIn (allOf deps) d.base then { d with base := File.pathed (((theirs.lookup p).map (·.as)).getD "?") n } else
    if d.base.startsWith "Rt." || (File.types parts).contains d.base then d else
    match theirs.find? fun (_, f) => (File.types f.has).contains d.base with | some (_, f) => { d with base := File.pathed f.as d.base } | none => d
  Dyn.Text.lookAt ofText
    { main, theirs := read, called := fun p x => File.pathed (((theirs.lookup p).map (·.as)).getD "?") x, type
      hidden := fun p => !parts.fns.any fun m => m.shown && m.fn.name == p, not := twice (parts.path :: theirs.map (·.2.has.path)) } cfg st { w with variant := fun k => "." ++ upperName k } js pub deps

/-- What the printer was given. -/
def worldOf (st : St) (roots : List Name) (outer : String) : MetaM (Option Check.World) := do
  let seen ← IO.mkRef (none : Option Check.World)
  discard <| moduleText st roots outer (look := fun w _ _ _ => seen.set (some w))
  seen.get
/-- Proves the theorems of the roots, about the file's methods: their names, and what of the file is not as the proofs say. -/
def proveText (text : String) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (pub : List (String × String)) (key : Name := .anonymous) (deps : List Dep := []) (at_ : String := "gen.P") (look := false) : MetaM (List Name × List String) :=
  Dyn.Text.prove (compareOnly := look) ofText cfg base key st roots pub (worldOf st pubRoots ((at_.splitOn ".").getLastD "")) fun w js => lookAt at_ text cfg st w js pub deps

end Leanto.Backend.Java
