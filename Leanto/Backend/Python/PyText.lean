import Leanto.Backend.Python.PyReal
import Leanto.Backend.Python.PyPrint
import Leanto.Backend.Text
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
open Check.Read (X S Fun Tok Word)

deriving instance ToExpr for Cls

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
structure FileOf where
  fns : List Fun
  classes : List Cls
  names : List String
  not : List String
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

/-- The names of the variables of `f`, whose types are those of `ts`: none is in `used`. -/
def localsOf (types : List (String × Data)) (c : Dyn.Tree.Cx) (used : List String) (f : JFn) (ts : List Ty) : List (String × String × Ty) :=
  let ps := f.params.zip ts
  (ps ++ Dyn.Tree.scan Tree.how types { c with vars := ps.map fun (x, t) => (x, x, t) } f.body).foldl (init := []) fun ls (x, t) =>
    if ls.any (·.1 == x) then ls else ls ++ [(x, freeName (used ++ (ls.map (·.2.1)).reverse) (wanted x), t)]

/-- What a file was found to be, against the program that it is the code of. -/
structure Found where
  own : List Fun
  classes : List Cls
  /-- what the names in the file are, those of what it imports by their paths -/
  world : Check.World
  /-- the file, and those that it imports -/
  units : List Unit'
  spelling : Spelling
  /-- the functions that the host calls and that only call another: that one, and the types of the arguments -/
  calls : List (String × String × List Ty)
  /-- what isn't written as the proofs say -/
  not : List String

/-- The names that no variable of a file has. -/
def usedIn (w : Check.World) (pub : List (String × String)) : List String := reserved ++ w.fns.map (·.2) ++ pub.map (·.2)
/-- A file that it imports: how a file with this path names it, and how it names rt.py's package. `at_`: the path of the file that is
proved; a path is a module's names with points between them. -/
def relative (from_ to : String) : String :=
  let a := from_.splitOn "."; let b := to.splitOn "."
  let common := ((a.dropLast.zip b.dropLast).takeWhile fun p => p.1 == p.2).length
  "".pushn '.' (a.length - common) ++ ".".intercalate (b.drop common)
def runtimeOf (path : String) : String := "".pushn '.' (path.splitOn ".").length

/-- `pub`: the names under which the exported functions are called. -/
def lookAt (at_ text : String) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) (deps : List Dep := []) : Found :=
  let P : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let deps' := allOf deps
  let files (p : String) := deps'.map fun d => (relative p d.path, d.path)
  let main := readFile "" (runtimeOf at_) (files at_) text
  let theirs := deps'.map fun d => (d.path, readFile d.path (runtimeOf d.path) (files d.path) d.text)
  let mine := main.fns.map (·.name)
  let all := main.fns ++ theirs.flatMap (·.2.fns)
  let classes := Tree.rtClasses ++ main.classes ++ theirs.flatMap (·.2.classes)
  let where_ := whereIs (all.map (·.name))
  let units := deps.flatMap (·.units P st.plain.toList (fun p => ((theirs.lookup p).map (·.fns.map (·.name))).getD []) where_ pathed)
  let direct := deps.flatMap fun d => ((units.lookup d.path).map (·.fns.list)).getD []
  let here := w.fns.filter fun (_, n) => mine.contains n
  let fns := here ++ direct.filter fun (f, _) => (here.lookup f).isNone
  let units := { own := places where_ mine, fns := .of fns, used := usedIn w pub } :: (units.foldl (fun us u => if us.any (·.1 == u.1) then us else us ++ [u]) []).map (·.2)
  -- a type that another file has goes by its path
  let types := (Dyn.Tree.optional w.types).map fun (l, d) =>
    let has (ns : List String) (n : String) := ns.contains n || d.ctors.any fun (k, _) => ns.contains (n ++ Ruby.constant k)
    if d.base.startsWith "rt." || has main.names d.base then (l, d) else
    match theirs.find? fun (p, f) => has f.names (pathed p d.base) with
    | some (p, _) => (l, { d with base := pathed p d.base }) | none => (l, d)
  let w := { w with types, fns, variant := Ruby.constant }
  let sp := { spelling w js id with vars := [] }
  let types := Table.of w.types; let sigs := Table.of w.sigs
  let W := Dyn.Tree.world sp (.of []) types (.of w.fns) sigs
  let taken := (Tree.taken all classes).eraseDups
  let no : Table Unit := .of (taken.map (·, ()))
  let units := units.map fun u => { u with no, vars := .of ((u.fns.list.filter (u.own.has ·.2)).filterMap fun (f, _) => do
    return (f, localsOf w.types (Dyn.Tree.unit sp (.of []) types sigs u f) u.used (← js.lookup f) (← w.sigs.lookup f).1)) }
  let bad := Tree.badArg W
  let calls := pub.filterMap fun (f, p) => do
    let t := (st.twins.lookup f).getD f
    let n ← w.fns.lookup t; let (ts, _) ← w.sigs.lookup t
    if n != p && Dyn.Tree.isWrapper bad taken all p n ts then some (p, n, ts) else none
  let known := w.fns.map (·.2) ++ calls.map (·.1)
  { own := all, classes, world := w, units, spelling := sp, calls
    not := main.not ++ theirs.flatMap (·.2.not) ++ ((P.filter fun p => !fnWritten cfg (Dyn.Tree.fnAgrees Tree.wr Tree.how bad (Dyn.Tree.unit sp (.of []) types sigs) all) units p).map (·.1)) ++
      -- a function that the file has no name for, though one of it calls it: of an exported one alone it is asked here
      ((pub.filter fun (f, _) => (w.fns.lookup f).isNone).map (·.1)) ++
      ((pub.filter fun (f, p) => w.fns.lookup f != some p && !calls.any (·.1 == p)).map fun (_, p) => s!"{p}, as the host calls it") ++
      -- a function that is none of the program's
      mine.filter (!known.contains ·) ++ twice (Tree.taken all classes) ++
      ((w.types.filter fun (l, d) => !W.okData l d).map fun (l, _) => s!"the type {l}") ++
      (w.types.flatMap fun (_, d) => (Dyn.Tree.classesOf W d).filterMap fun (f, fs) => if Tree.classOk W classes f fs then none else some s!"the class {f}") }

/-- What the printer was given. -/
def worldOf (st : St) (roots : List Name) : MetaM (Option Check.World) := do
  let seen ← IO.mkRef (none : Option Check.World)
  discard <| moduleText st roots "." (look := fun w _ _ _ => seen.set (some w))
  seen.get
/-- Proves the theorems of the roots, about the file's functions: their names, and what of the file is not as the proofs say. `at_`: the
file's path, with points. -/
def proveText (text : String) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (pub : List (String × String)) (key : Name := .anonymous) (deps : List Dep := []) (at_ : String := "p") : MetaM (List Name × List String) := do
  let some js := toJS cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Python"
  let some w ← worldOf st pubRoots | return ([], ["no functions"])
  let found := lookAt at_ text cfg st w js pub deps
  unless found.not.isEmpty do return ([], found.not)
  let w := found.world
  let sp := toExpr found.spelling; let types := toExpr (Table.of w.types); let sigs := toExpr (Table.of w.sigs); let fns := toExpr (Table.of w.fns)
  let words := toExpr (Table.of ([] : List (String × String))); let str := mkConst ``String; let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let hold := mkConst ``Model.pyHold
  let F := mkConst (base ++ key ++ `python ++ `functions); let W := mkConst (base ++ key ++ `python ++ `world)
  let bad := mkApp (mkConst ``Tree.badArg) W
  let taken (known : Array Expr) := mkApp2 (mkConst ``Tree.taken) F known[1]!
  let thms ← Text.prove
    { code := `python, lang := ``pyLang, val := ``Dyn.Val, holds := ``Tree.holds, world := ``Dyn.W, worldOk := ``Dyn.W.okTypes, fn := mkConst ``Fun
      textOk := ``Tree.text_ok, wrapped := (``Dyn.Tree.areWrappers, ``Dyn.Tree.areWrappers.head, ``Dyn.Tree.areWrappers.tail, ``Tree.wrapped_ok), real := some ``Real.real_ok }
    { fns := .of w.fns, world := mkAppN (mkConst ``Dyn.Tree.world) #[sp, words, types, fns, sigs], sigs := .of w.sigs
      known := [(`cx, mkForall `u .default (mkConst ``Unit') (mkForall `f .default str (mkConst ``Dyn.Tree.Cx)), mkAppN (mkConst ``Dyn.Tree.unit) #[sp, words, types, sigs]),
        (`cs, toTypeExpr (List Cls), toExpr found.classes)]
      agrees := fun known F => mkAppN (mkConst ``Dyn.Tree.fnAgrees) #[mkConst ``Tree.wr, mkConst ``Tree.how, bad, known[0]!, F]
      files := found.units, functions := toExpr found.own
      calls := found.calls.map fun (p, n, ts) => (n, p, toExpr (p, n, ts), #[mkStrLit p, mkStrLit n, toExpr ts]), callsT := toTypeExpr (String × String × List Ty)
      callsWith := fun known _ => #[bad, taken known], callsAsk := [`hW, `hN, `hD, `cs]
      facts := fun known hW => [(`hB, mkAppN (mkConst ``Dyn.Tree.unit_bases) #[hold, sp, words, types, fns, sigs, taken known, hW, toExpr found.units, yes]), (`hC, mkAppN (mkConst ``Dyn.Tree.unit_sigs) #[sp, words, types, fns, sigs]),
        (`hD, yes), (`hN, mkApp4 (mkConst ``Names.nodup_of) (taken known) (toExpr ((Tree.taken found.own found.classes).map (·.toList))) (rflOf (toTypeExpr (List String)) (taken known)) (rflOf (mkConst ``Bool) (mkConst ``Bool.true)))] }
    cfg base (base ++ key) st roots
  return (thms, Text.missing `python w.fns st pub thms (found.calls.map fun (p, n, _) => (p, n)))

end Leanto.Backend.Python
