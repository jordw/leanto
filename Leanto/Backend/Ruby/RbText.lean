import Leanto.Backend.Ruby.RbFile
/-!
# The theorem of each exported function, from Lean to the Ruby file

`proveText` reads the text of a generated file and has the kernel compare its methods and classes with those that the proofs are
about (RbHost.lean). The theorem `f.ruby.file` is then about the methods and classes that the text reads as, with those of
rt.rb as they were read from it (RbReal.lean).
-/
namespace Leanto.Backend.Ruby
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data freeName)
open Leanto.Backend.Tree Leanto.Backend.Text
open Leanto.Backend.Dyn (Cls)
open Leanto.Backend.Dyn.Text (Found)
open Check.Read (X S Fun Tok Word)

/-! ## The program that a file is compared with -/

/-- How the file `from_` names the file `to`; a path has `/` between its parts. -/
def relative (from_ to : String) : String :=
  let a := (from_.splitOn "/").dropLast; let b := to.splitOn "/"
  let common := ((a.zip b).takeWhile fun p => p.1 == p.2).length
  let ups := List.replicate (a.length - common) ".."
  (if ups.isEmpty then "./" else "") ++ "/".intercalate (ups ++ b.drop common)
def runtimeOf (path : String) : String := String.join ((path.splitOn "/").drop 1 |>.map fun _ => "../") ++ "rt"

/-- The names that no variable of a file has. -/
def usedIn (w : Check.World) (pub : List (String × String)) : List String := notVars (w.fns.map (·.2) ++ pub.map (·.2))
/-- What the shared part of the proof (Dyn/Text.lean) is given. -/
def ofText : Dyn.Text.Language where
  code := `ruby
  lang := ``rbLang
  hold := ``Model.rbHold
  wr := (Tree.wr, ``Tree.wr)
  how := (Tree.how, ``Tree.how)
  name := snake
  badArg := (Tree.badArg, mkApp (mkConst ``Tree.badArg))
  taken := (Tree.taken, ``Tree.taken)
  rtClasses := Tree.rtClasses
  classOk := Tree.classOk
  word := snake
  usedIn
  holds := ``Tree.holds
  textOk := ``Tree.text_ok
  wrappedOk := ``Tree.wrapped_ok
  realOk := ``Real.real_ok
/-- `pub`: the names under which the exported functions are called. `at_`: the file's path. -/
def lookAt (at_ text : String) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) (deps : List Dep := []) : Found :=
  match (do
    let main ← File.parse text
    let theirs ← (allOf deps).mapM fun d => do let p ← File.parse d.text; return (d.path, (⟨p.module_, p⟩ : File.At))
    return (main, theirs) : Except String _) with
  | .error e => { world := w, not := [e] }
  | .ok (parts, theirs) =>
  let files (p : String) := theirs.map fun (q, f) => (relative p q, f)
  let main := File.read ⟨"", parts⟩ (runtimeOf at_) (files at_)
  let read := theirs.map fun (p, f) => (p, File.read f (runtimeOf p) (files p))
  let type (d : Data) := if let some (p, n) := calledIn (allOf deps) d.base then { d with base := File.pathed (((theirs.lookup p).map (·.as)).getD "?") n } else
    if d.base.startsWith "Rt::" || parts.types.contains d.base then d else
    match theirs.find? fun (_, f) => f.has.types.contains d.base with | some (_, f) => { d with base := File.pathed f.as d.base } | none => d
  Dyn.Text.lookAt ofText
    { main, theirs := read, called := fun p x => File.pathed (((theirs.lookup p).map (·.as)).getD "?") x, type
      hidden := parts.hidden.contains, not := twice (parts.module_ :: theirs.map (·.2.as)) } cfg st w js pub deps

/-- What the printer was given. -/
def worldOf (st : St) (roots : List Name) : MetaM (Option Check.World) := do
  let seen ← IO.mkRef (none : Option Check.World)
  discard <| moduleTexts st roots "M" (look := fun w _ _ _ => seen.set (some w))
  seen.get
/-- Proves the theorems of the roots, about the file's methods: their names, and what of the file is not as the proofs say. -/
def proveText (text : String) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (pub : List (String × String)) (key : Name := .anonymous) (deps : List Dep := []) (at_ : String := "p") (look := false) : MetaM (List Name × List String) :=
  Dyn.Text.prove (compareOnly := look) ofText cfg base key st roots pub (worldOf st pubRoots) fun w js => lookAt at_ text cfg st w js pub deps

end Leanto.Backend.Ruby
