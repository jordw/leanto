import Leanto.Backend.Go.GoHost
import Leanto.Backend.Go.GoPrint
import Leanto.Backend.Go.GoReal
import Leanto.Backend.Check.Quote
import Leanto.Backend.Text
import Leanto.Backend.Dyn.Stmts
/-!
# The theorem of each exported function, from Lean to the Go file

`proveFile` has the kernel compare the functions of a generated file, as the tree that its text is printed from (GoSyntax.lean), with those that the
proofs are about (GoFile.lean). The theorem `f.golang.file` is then about that tree's, with the functions of the files in rt/ (GoReal.lean). What is
left to the printer is that the text is the tree; the text is read back too, and has to be the same (`misread`).
-/
namespace Leanto.Backend.Go
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree Leanto.Backend.Text
open Check.Read (X S Fun Tok Word mapX mapS)

/-! ## The files -/

/-- What a file is, whose path is `path` (none: the file that is proved): its functions, by their names here, and what keeps it from being what gen
writes. -/
structure FileOf where
  fns : List Fun
  not : List String
/-- … and how what it names is named here. `runtime`: rt.go's package; `packages`: those of the other files. -/
def partOf (runtime path : String) (packages : List String) (f : GoFile) : FileOf × (String → String) :=
  let aliases := f.imports.filter fun (_, p) => packages.contains p
  let names := f.names
  let g (x : String) : String := if names.contains x then pathed path x else match x.splitOn "." with
    | [a, y] => match aliases.lookup a with | some p => pathed p y | none => x
    | _ => x
  let taken := names ++ f.imports.map (·.1) ++ reserved.filter (· != "_")
  let fns := f.functions
  ({ fns := fns.map fun h => { h with name := pathed path h.name, body := h.body.map (mapS (renameX g)) }
     not := f.odd ++ (if f.rt == runtime then [] else [s!"the runtime in {f.rt}"]) ++
       (f.imports.filterMap fun (a, p) => if packages.contains p then none else some s!"import {a} {p}") ++
       ((fns.filter fun h => (h.params.map (·.1) ++ declaredIn h.body).any taken.contains).map (·.name)) ++
       twice (names ++ f.imports.map (·.1)) ++ (names ++ f.imports.map (·.1)).filter reserved.contains }, g)

/-! ## The program that it is compared with -/

/-- A name without the number at its end, which starts a new one. -/
def stem (x : String) : String := match (x.toList.reverse.dropWhile Char.isDigit).reverse with | [] => "x" | cs => String.ofList cs
/-- The names of the variables of `f`, whose types are those of `ts`: none is in `used`. -/
def localsOf (used : List String) (f : JFn) (ts : List Ty) : List (String × String × Ty) :=
  (f.params.zip ts ++ decls f.body).foldl (init := []) fun ls (x, t) =>
    if ls.any (·.1 == x) then ls else ls ++ [(x, freeName (used ++ ls.map (·.2.1)) x, t)]

/-- How the names of the program are written, in files with the variables that `units` say. -/
def spellingOf (w : Check.World) (js : JProg) (units : List Unit') : Spelling :=
  let hints := units.flatMap (·.vars.list.flatMap (·.2.map (·.2.1))) ++ w.types.flatMap fun (_, d) => d.ctors.flatMap (·.2.map (fun (f, _) => uncap (camel f)))
  let sp := spelling { w with variant := exported } js stem (["head", "tail"] ++ hints)
  { sp with vars := sp.vars.filter fun (x, _) => (x.toList.getLast?.map Char.isDigit).getD false }
/-- What a file was found to be, against the program that it is the code of. -/
structure Found where
  own : List Fun
  /-- what the names in the file are, those of what it imports by their paths -/
  world : Check.World
  /-- the file, and those that it imports -/
  units : List Unit'
  spelling : Spelling
  /-- the functions that the host calls, what each calls, and the types of the arguments -/
  calls : List (String × String × List Ty)
  checkers : Tree.Checkers
  /-- what isn't written as the proofs say -/
  not : List String

/-- `pub`: the names under which the exported functions are called. -/
def lookAt (runtime : String) (f : GoFile) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) (deps : List Dep := []) : Found :=
  let P : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let deps' := allOf deps
  let packages := deps'.map (·.path)
  let (main, here) := partOf runtime "" packages f
  let theirs := deps'.map fun d => (d.path, match d.source with
    | .go f => (partOf runtime d.path packages f).1
    | _ => { fns := [], not := [s!"{d.path}, which is no tree"] })
  let mine := main.fns.map (·.name)
  let all := main.fns ++ theirs.flatMap (·.2.fns)
  let (fns, units) := unitsOf P st deps w.fns mine (theirs.map fun (p, f) => (p, f.fns.map (·.name))) pathed w.used
  let units := units.map fun u => { u with vars := .of ((u.fns.list.filter (u.own.has ·.2)).filterMap fun (f, _) => return (f, localsOf u.used (← js.lookup f) (← w.sigs.lookup f).1)) }
  -- a type that another file has goes by its path
  let types := w.types.map fun (l, d) => (l, { d with base := here d.base })
  let w := { w with types, fns }
  let sp := spellingOf w js units
  let types := Table.of w.types; let sigs := Table.of w.sigs
  let W := Tree.world sp types (.of w.fns) sigs
  let checkers := if Tree.checkersOK W w.checkers all then w.checkers else []
  let calls := w.wraps.filter fun (p, n, ts) => Tree.isWrapper checkers all p n ts
  let known := w.fns.map (·.2) ++ calls.map (·.1) ++ checkers.map (·.2)
  { own := all, world := w, units, spelling := sp, calls, checkers
    not := main.not ++ theirs.flatMap (·.2.not) ++ ((P.filter fun p => !fnWritten cfg (Tree.fnAgrees (Tree.unit sp types sigs) all) units p).map (·.1)) ++
      -- a function that the file has no name for, though one of it calls it: of an exported one alone it is asked here
      ((pub.filter fun (f, _) => (w.fns.lookup f).isNone).map (·.1)) ++
      ((pub.filter fun (f, p) => w.fns.lookup f != some p && !calls.any (·.1 == p)).map fun (_, p) => s!"{p}, as the host calls it") ++
      -- a function that is none of the program's
      mine.filter (!known.contains ·) ++
      (if W.field "head" == "Head" && W.field "tail" == "Tail" then [] else ["the names of a list's fields"]) ++
      ((w.types.filter fun (l, d) => !W.okData l d).map fun (l, _) => s!"the type {l}") ++ (Tree.builtins.filter (all.map (·.name)).contains) }

/-- What of the text of `f` doesn't read as `f`. -/
def misread (f : GoFile) : List String :=
  -- (the reader knows no literal of a type of another package)
  let plain (s : String) : String := f.imports.foldl (fun s (a, _) => if a == "rt" then s else s.replace (a ++ ".") (a ++ "_")) s
  let words : X → X := mapX fun | .str s => .str (plain s) | e => e
  let bare (b : List S) : List S := Dyn.Tree.bareS (b.map (mapS (words ∘ renameX plain)))
  f.items.filterMap fun
  | .fn g => do
    let h ← g.erase
    match Read.readFn (plain ("\n".intercalate { g with doc := [] }.lines)) with
    | .ok r => if r.name == h.name && r.args == h.args && Check.Read.oneSs (bare r.body) (bare h.body) then none else some s!"{g.name}, as it is read"
    | .error e => some s!"{g.name}: {e}"
  | _ => none

/-- What the printer was given. -/
def worldOf (st : St) (roots : List Name) (L : Links := {}) : MetaM (Option Check.World) := do
  let seen ← IO.mkRef (none : Option Check.World)
  discard <| moduleText st roots "p" (look := fun w _ _ _ => seen.set (some w)) (L := L)
  seen.get
/-- Proves the theorems of the roots, about the file's functions: their names, and what of the file is not as the proofs say. -/
def proveFile (f : GoFile) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (pub : List (String × String)) (key : Name := .anonymous) (deps : List Dep := []) (runtime : String := "leanto/rt") (look := false)
    (L : Links := {}) : MetaM (List Name × List String) := do
  let some js := toJS cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Go"
  let some w ← worldOf st pubRoots L | return ([], ["no functions"])
  let found := lookAt runtime f cfg st w js pub deps
  let found := { found with not := found.not ++ misread f }
  if look || !found.not.isEmpty then return ([], found.not)
  let w := found.world
  let sp := toExpr found.spelling; let types := toExpr (Table.of w.types); let sigs := toExpr (Table.of w.sigs); let fns := toExpr (Table.of w.fns)
  let str := mkConst ``String
  let thms ← Text.prove
    { code := `golang, lang := ``goLang, val := ``Model.Val, holds := ``Tree.holds, world := ``Tree.W, worldOk := ``Tree.W.ok, fn := mkConst ``Fun
      textOk := ``Tree.text_ok, wrapped := (``Tree.areWrappers, ``Tree.areWrappers.head, ``Tree.areWrappers.tail, ``Tree.wrapped_ok), real := some ``Real.real_ok }
    { fns := .of w.fns, world := mkAppN (mkConst ``Tree.world) #[sp, types, fns, sigs], sigs := .of w.sigs
      known := [(`T, toTypeExpr Tree.Checkers, toExpr found.checkers), (`cx, mkForall `u .default (mkConst ``Unit') (mkForall `f .default str (mkConst ``Tree.Cx)), mkAppN (mkConst ``Tree.unit) #[sp, types, sigs])]
      agrees := fun known F => mkApp2 (mkConst ``Tree.fnAgrees) known[1]! F
      files := found.units, functions := toExpr found.own
      calls := found.calls.map fun (p, n, ts) => (n, p, toExpr (p, n, ts), #[mkStrLit p, mkStrLit n, toExpr ts]), callsT := toTypeExpr (String × String × List Ty)
      callsWith := fun known W => #[W, known[0]!], callsAsk := [`hW, `hN, `T], callsKnow := [`T]
      facts := fun _ hW => [(`hB, mkAppN (mkConst ``Tree.unit_bases) #[sp, types, fns, sigs, hW]), (`hC, mkAppN (mkConst ``Tree.unit_sigs) #[sp, types, fns, sigs]),
        (`hN, differ (Tree.builtins ++ found.own.map (·.name)) (mkConst ``Tree.builtins) (mkConst ``Fun.name) (toExpr found.own))] }
    cfg base (base ++ key) st roots
  -- (a twin that the host has no need of isn't in the file)
  return (thms, Text.missing `golang w.fns st pub thms (found.calls.map fun (p, n, _) => (p, n)))

end Leanto.Backend.Go
