import Leanto.Backend.Java.JavaFile
import Leanto.Backend.Java.JavaRead
/-!
# The theorem of each exported function, from Lean to the Java file

`proveFile` has the kernel compare the methods and records of a generated file, as the tree that its text is printed from (JavaAst.lean) means them
(JavaFile.lean), with those that the proofs are about (JavaHost.lean). The theorem `f.java.file` is then about those, with Rt.java's (JavaReal.lean).
What is left to the printer is that the text is the tree; the text is read back too, and has to be the same (`misread`).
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
/-- What keeps the text of the tree from being read as the tree, by the reader that leanto had before its files were trees. -/
partial def asRead : Ast.E → X
  | .id x => match x.splitOn "." with | y :: fs => fs.foldl X.mem (.id y) | [] => .id x
  | .int n long => .int n (if long then "L" else "")
  | .chr c => .chr c.toNat
  | .str s => .str s
  | .un o e => .un o (asRead e)
  | .bin o a b => .bin o (asRead a) (asRead b)
  | .cond q a b => .cond (asRead q) (asRead a) (asRead b)
  | .call f es => .call (asRead f) (es.map asRead)
  | .mem e f => .mem (asRead e) f
  | .idx e i => .idx (asRead e) (asRead i)
  | .new c diamond es => .new (if diamond then c ++ "<>" else c) (es.map asRead)
  | .is e t y => .isA (asRead e) [typeRead t] y
  | .cast t e => .cast (typeRead t) (asRead e)
  | .lambda x e => .obj "lambda" [(x, asRead e)]
  | .array .. | .type _ => .id "?"
where typeRead (t : Ast.Ty) : String := t.text.replace " " ""
partial def stmtRead : Ast.S → S
  | .decl x t e => .decl x (asRead.typeRead t) (e.map asRead)
  | .set (.id x) e => .set x (asRead e)
  | .ret e => .ret (asRead e)
  | .throw e => .run (.call (.id "throw") [asRead e])
  | .run e => .run (asRead e)
  | .cont => .cont
  | .block b => .block (b.map stmtRead)
  | .ifS q a b => .ifS (asRead q) (a.map stmtRead) (b.map stmtRead)
  | .whileS _ b => .loop (b.map stmtRead)
  | .switch e cs d => .switch (asRead e) (cs.map fun (c, b) => match c with
      | .consts cs => (cs.map .id, none, b.map stmtRead) | .type t y => ([.id (asRead.typeRead t)], some y, b.map stmtRead)) (d.map (·.map stmtRead))
  | _ => .brk
def misread (f : Ast.File) (p : File.Parts) : List String := match Read.file reservedTypes f.text with
  | .error e => [e]
  | .ok r =>
    let fields (fs : List (String × Ast.Ty)) := fs.map fun (x, t) => (x, asRead.typeRead t)
    let ss (a : List S) (b : List Ast.S) : Bool := Check.Read.oneSs a (b.map stmtRead)
    (if r.path == p.path && r.outer == p.outer && r.numbers == p.numbers && r.unions == p.unions && r.enums == p.enums then [] else ["the file, as it is read"]) ++
    (if r.classes.length == p.classes.length && r.fns.length == p.fns.length then [] else ["how much there is, as it is read"]) ++
    ((r.classes.zip p.classes).filterMap fun (a, b) =>
      if a.name == b.name && a.of == b.of && a.params == b.params && a.fields == fields b.fields && ss a.checks b.checks then none else some s!"{b.name}, as it is read") ++
    (r.fns.zip p.fns).filterMap fun (a, b) =>
      if a.fn.name == b.name && a.fn.params == fields b.params && a.gives == asRead.typeRead b.gives && a.shown == File.shown b && ss a.fn.body b.body then none else some s!"{b.name}, as it is read"

/-- `pub`: the names under which the exported functions are called. `at_`: the file's class, with its package. -/
def lookAt (at_ : String) (f : Ast.File) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) (deps : List Dep := []) : Found :=
  let parts (path : String) (f : Ast.File) : File.Parts := let p := File.partsOf f; { p with not := File.odd f p ++ if p.path == path then [] else [s!"{p.path}, not {path}"] }
  let theirs : List (String × File.At) := (allOf deps).map fun d => match d.source with
    | .java f => (d.path, ⟨d.path, parts d.path f⟩) | _ => (d.path, ⟨d.path, { path := d.path, outer := "", not := ["no tree"] }⟩)
  let parts := parts at_ f
  let main := File.read ⟨"", parts⟩ (theirs.map (·.2))
  let main := { main with not := main.not ++ parts.not ++ misread f parts }
  let read := theirs.map fun (p, f) => (p, let r := File.read f (⟨"", parts⟩ :: (theirs.filter (·.1 != p)).map (·.2)); { r with not := r.not ++ f.has.not })
  let type (d : Data) :=
    -- (a record of an interface has its types by the file's class)
    let d := if d.base.startsWith (parts.outer ++ ".") then { d with base := (d.base.drop (parts.outer.length + 1)).toString } else d
    if d.base.startsWith "Rt." || (File.types parts).contains d.base then d else
    -- (another file's, by that file's class)
    match theirs.find? fun (p, f) => d.base.startsWith (p ++ ".") && (File.types f.has).contains (d.base.drop (p.length + 1)).toString with
      | some (p, f) => { d with base := File.pathed f.as (d.base.drop (p.length + 1)).toString } | none => d
  Dyn.Text.lookAt ofText
    { main, theirs := read, called := fun p x => File.pathed (((theirs.lookup p).map (·.as)).getD "?") x, type
      hidden := fun p => !parts.fns.any fun m => File.shown m && m.name == p, not := twice (parts.path :: theirs.map (·.2.has.path)) } cfg st { w with variant := fun k => "." ++ upperName k } js pub deps

/-- What the printer was given. -/
def worldOf (st : St) (roots : List Name) (outer : String) (L : Links := {}) : MetaM (Option Check.World) := do
  let seen ← IO.mkRef (none : Option Check.World)
  discard <| moduleText st roots outer (look := fun w _ _ _ => seen.set (some w)) (L := L)
  seen.get
/-- Proves the theorems of the roots, about the file's methods: their names, and what of the file is not as the proofs say. -/
def proveFile (f : Ast.File) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (pub : List (String × String)) (key : Name := .anonymous) (deps : List Dep := []) (at_ : String := "gen.P") (look := false)
    (L : Links := {}) : MetaM (List Name × List String) :=
  Dyn.Text.prove (compareOnly := look) ofText cfg base key st roots pub (worldOf st pubRoots ((at_.splitOn ".").getLastD "") L) fun w js => lookAt at_ f cfg st w js pub deps

end Leanto.Backend.Java
