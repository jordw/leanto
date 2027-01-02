import Leanto.Backend.Ruby.RbFile
/-!
# The theorem of each exported function, from Lean to the Ruby file

`proveFile` has the kernel compare the methods and classes of a generated file, as the tree that its text is printed from (RbSyntax.lean), with
those that the proofs are about (RbHost.lean). The theorem `f.ruby.file` is then about that tree's, with those of rt.rb (RbReal.lean). What is left
to the printer is that the text is the tree; the text is read back too, and has to be the same (`misread`).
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
def lookAt (at_ : String) (f : RbFile) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) (deps : List Dep := []) : Found :=
  let all := (allOf deps).map fun d => match d.source with
    | .rb g => let p := g.parts; (d.path, (⟨p.module_, p⟩ : File.At), g.odd)
    | _ => (d.path, ⟨d.path, { module_ := d.path, requires := [] }⟩, [s!"{d.path}, which is no tree"])
  let theirs := all.map fun (p, f, _) => (p, f)
  let parts := f.parts
  let files (p : String) := theirs.map fun (q, f) => (relative p q, f)
  let main := File.read ⟨"", parts⟩ (runtimeOf at_) (files at_)
  let read := theirs.map fun (p, f) => (p, File.read f (runtimeOf p) (files p))
  -- (the name of a type of another file is that file's module's, and as it is written here)
  Dyn.Text.lookAt ofText
    { main, theirs := read, called := fun p x => File.pathed (((theirs.lookup p).map (·.as)).getD "?") x, type := id
      hidden := parts.hidden.contains, not := f.odd ++ all.flatMap (·.2.2) ++ twice (parts.module_ :: theirs.map (·.2.as)) } cfg st w js pub deps

/-- What of the text of `f` doesn't read as `f`. -/
def misread (f : RbFile) : List String := match File.parse f.text with
  | .error e => [e]
  | .ok b =>
    let a := f.parts
    (if a.module_ == b.module_ && a.requires == b.requires && a.classes == b.classes && a.unions == b.unions && a.enums == b.enums && a.hidden.all b.hidden.contains && a.hidden.length == b.hidden.length &&
      a.fns.length == b.fns.length then [] else ["the file, as it is read"]) ++
      (a.fns.zip b.fns).filterMap fun (g, h) => if g.name == h.name && g.args == h.args && Check.Read.oneSs (Dyn.Tree.bareS g.body) (Dyn.Tree.bareS h.body) then none else some s!"{g.name}, as it is read"

/-- What the printer was given. -/
def worldOf (st : St) (roots : List Name) (L : Links := {}) : MetaM (Option Check.World) := do
  let seen ← IO.mkRef (none : Option Check.World)
  discard <| moduleText st roots ["M"] (look := fun w _ _ _ => seen.set (some w)) (L := L)
  seen.get
/-- Proves the theorems of the roots, about the file's methods: their names, and what of the file is not as the proofs say. -/
def proveFile (f : RbFile) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (pub : List (String × String)) (key : Name := .anonymous) (deps : List Dep := []) (at_ : String := "p") (look := false)
    (L : Links := {}) : MetaM (List Name × List String) :=
  Dyn.Text.prove (compareOnly := look) ofText cfg base key st roots pub (worldOf st pubRoots L) fun w js =>
    let found := lookAt at_ f cfg st w js pub deps
    { found with not := found.not ++ misread f }

end Leanto.Backend.Ruby
