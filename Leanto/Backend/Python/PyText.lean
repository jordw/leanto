import Leanto.Backend.Python.PyReal
import Leanto.Backend.Python.PyPrint
import Leanto.Backend.Dyn.Text
/-!
# The theorem of each exported function, from Lean to the Python file

`proveText` reads the text of a generated file and has the kernel compare its functions and classes with those that the proofs are
about (PyHost.lean). The theorem `f.python.file` is then about the functions and classes that the text reads as, with those
of rt.py as they were read from it (PyReal.lean).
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

/-- Letters that Python takes as they are written: of others it may take two names for one (NFKC). -/
def keptChar (c : Char) : Bool :=
  let n := c.toNat
  n < 0x80 || (0xc0 ≤ n && n ≤ 0x17f && ![0xd7, 0xf7, 0x132, 0x133, 0x13f, 0x140, 0x149, 0x17f].contains n) || (0x391 ≤ n && n ≤ 0x3c9 && n != 0x3a2) ||
    (0x400 ≤ n && n ≤ 0x481) || (0x4e00 ≤ n && n ≤ 0x9fa5)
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
def usedIn (w : Check.World) (pub : List (String × String)) : List String := reserved ++ w.fns.map (·.2) ++ pub.map (·.2)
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
/-- `pub`: the names under which the exported functions are called. -/
def lookAt (at_ text : String) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) (deps : List Dep := []) : Found :=
  let all := allOf deps
  let theirs := all
  let files (p : String) := theirs.map fun d => (relative p d.path, d.path)
  let main := readFile "" (runtimeOf at_) (files at_) text
  let theirs := theirs.map fun d => (d.path, readFile d.path (runtimeOf d.path) (files d.path) d.text)
  let type (d : Data) :=
    let has (ns : List String) (n : String) := ns.contains n || d.ctors.any fun (k, _) => ns.contains (n ++ Ruby.constant k)
    if let some (p, n) := calledIn all d.base then { d with base := pathed p n } else
    if d.base.startsWith "rt." || has main.names d.base then d else
    match theirs.find? fun (p, f) => has f.names (pathed p d.base) with | some (p, _) => { d with base := pathed p d.base } | none => d
  Dyn.Text.lookAt ofText { main := main.toPart, theirs := theirs.map fun (p, f) => (p, f.toPart), called := pathed, type } cfg st { w with variant := Ruby.constant } js pub deps

/-- What the printer was given. -/
def worldOf (st : St) (roots : List Name) : MetaM (Option Check.World) := do
  let seen ← IO.mkRef (none : Option Check.World)
  discard <| moduleText st roots "." (look := fun w _ _ _ => seen.set (some w))
  seen.get
/-- Proves the theorems of the roots, about the file's functions: their names, and what of the file is not as the proofs say. `at_`: the
file's path, with points. -/
def proveText (text : String) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (pub : List (String × String)) (key : Name := .anonymous) (deps : List Dep := []) (at_ : String := "p") (look := false) : MetaM (List Name × List String) :=
  Dyn.Text.prove (compareOnly := look) ofText cfg base key st roots pub (worldOf st pubRoots) fun w js => lookAt at_ text cfg st w js pub deps

end Leanto.Backend.Python
