import Leanto.Backend.Dyn.Host
import Leanto.Backend.Dyn.Classes
import Leanto.Backend.Dyn.Layout
import Leanto.Backend.Text
/-!
# From the text of a file of Python, Ruby or Java to the theorems about it

A language reads its files (`Files`). What of them isn't as the proofs say (`lookAt`), and the theorems (`prove`), are found in the same way for
the three.
-/
namespace Leanto.Backend.Dyn.Text
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data)
open Leanto.Backend.Tree Leanto.Backend.Text
open Check.Read (X S Fun)

deriving instance ToExpr for Cls

/-- What a language's own part of the proof has. (The names are those of the same things, for the theorems to be made of.) -/
structure Language where
  /-- the language's name in the theorems' names -/
  code : Name
  lang : Name
  hold : Name
  wr : Tree.Wr × Name
  how : Tree.How × Name
  /-- what a variable is called -/
  name : String → String
  /-- the check that an argument is of a type -/
  badArg : (W → X → Ty → S → Bool) × (Expr → Expr)
  /-- the names of a file's functions and classes -/
  taken : (List Fun → List Cls → List String) × Name
  rtClasses : List Cls
  classOk : W → List Cls → Data → String → List (String × Ty) → Bool
  /-- how the constructor of a type whose constructors hold nothing is written -/
  word : String → String
  /-- the names that no variable of a file has -/
  usedIn : Check.World → List (String × String) → List String
  holds : Name
  textOk : Name
  wrappedOk : Name
  realOk : Name

/-- What a file was read as, and what of it isn't as gen writes it. -/
structure Part where
  fns : List Fun := []
  classes : List Cls := []
  not : List String := []
/-- The file, and those that it imports by their paths. -/
structure Files where
  main : Part
  theirs : List (String × Part)
  /-- a function of the file with this path, as it is named here -/
  called : String → String → String
  /-- the name of a type, here: that of another file goes by its file -/
  type : Data → Data
  /-- a function that the host can't call -/
  hidden : String → Bool := fun _ => false
  /-- what else isn't as gen writes it -/
  not : List String := []

/-- What a file was found to be, against the program that it is the code of. -/
structure Found where
  own : List Fun := []
  classes : List Cls := []
  /-- what the names in the file are, those of what it imports by their files -/
  world : Check.World
  /-- the file, and those that it imports -/
  units : List Unit' := []
  spelling : Spelling := ⟨[], .of [], .of []⟩
  /-- the names of the constructors that hold nothing -/
  words : List (String × String) := []
  /-- the functions that the host calls and that only call another: that one, and the types of the arguments -/
  calls : List (String × String × List Ty) := []
  /-- what isn't written as the proofs say -/
  not : List String

/-- `pub`: the names under which the exported functions are called. -/
def lookAt (L : Language) (f : Files) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) (deps : List Dep) : Found :=
  let P : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let mine := f.main.fns.map (·.name)
  let all := f.main.fns ++ f.theirs.flatMap (·.2.fns)
  let classes := L.rtClasses ++ f.main.classes ++ f.theirs.flatMap (·.2.classes)
  let (fns, units) := unitsOf P st deps w.fns mine (f.theirs.map fun (p, f) => (p, f.fns.map (·.name))) f.called (L.usedIn w pub)
  let w := { w with fns, types := (Tree.optional w.types).map fun (l, d) => (l, f.type d) }
  let sp := { spelling w js id with vars := [] }
  let words := ((w.types.flatMap fun (_, d) => if d.shape == .enum then d.ctors.map (·.1) else []).eraseDups.map fun k => (k, L.word k)).filter fun (k, s) => k != s
  let types := Table.of w.types; let sigs := Table.of w.sigs; let wt := Table.of words
  let W := Tree.world sp wt types (.of w.fns) sigs
  let names := L.taken.1 all classes; let taken := names.eraseDups
  let no : Table Unit := .of (taken.map (·, ()))
  let units := units.map fun u => { u with no, vars := .of ((u.fns.list.filter (u.own.has ·.2)).filterMap fun (f, _) => do
    return (f, Layout.localsOf L.how.1 L.name w.types (Tree.unit sp wt types sigs u f) u.used (← js.lookup f) (← w.sigs.lookup f).1)) }
  let bad := L.badArg.1 W
  let calls := pub.filterMap fun (f, p) => do
    let t := (st.twins.lookup f).getD f
    let n ← w.fns.lookup t; let (ts, _) ← w.sigs.lookup t
    if n != p && Tree.isWrapper bad taken all p n ts then some (p, n, ts) else none
  let known := w.fns.map (·.2) ++ calls.map (·.1)
  { own := all, classes, world := w, units, spelling := sp, words, calls
    not := f.main.not ++ f.theirs.flatMap (·.2.not) ++ f.not ++
      ((P.filter fun p => !fnWritten cfg (Tree.fnAgrees L.wr.1 L.how.1 bad (Tree.unit sp wt types sigs) all) units p).map (·.1)) ++
      -- a function that the file has no name for, though one of it calls it: of an exported one alone it is asked here
      ((pub.filter fun (f, _) => (w.fns.lookup f).isNone).map (·.1)) ++
      ((pub.filter fun (g, p) => f.hidden p || (w.fns.lookup g != some p && !calls.any (·.1 == p))).map fun (_, p) => s!"{p}, as the host calls it") ++
      -- a function that is none of the program's
      mine.filter (!known.contains ·) ++ twice names ++
      ((w.types.filter fun (l, d) => !W.okData l d).map fun (l, _) => s!"the type {l}") ++
      (w.types.flatMap fun (_, d) => (Tree.classesOf W d).filterMap fun (f, fs) => if L.classOk W classes d f fs then none else some s!"the class {f}") }

/-- Proves the theorems of the roots, about the file's functions: their names, and what of the file is not as the proofs say. `world`: what the
printer was given. -/
def prove (L : Language) (cfg : ToJS.Cfg) (base key : Name) (st : St) (roots : List Name) (pub : List (String × String)) (world : MetaM (Option Check.World))
    (look : Check.World → JProg → Found) (compareOnly := false) : MetaM (List Name × List String) := do
  let some js := toJS cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no {L.code}"
  let some w ← world | return ([], ["no functions"])
  let found := look w js
  if compareOnly || !found.not.isEmpty then return ([], found.not)
  let w := found.world
  let sp := toExpr found.spelling; let types := toExpr (Table.of w.types); let sigs := toExpr (Table.of w.sigs); let fns := toExpr (Table.of w.fns)
  let words := toExpr (Table.of found.words); let str := mkConst ``String; let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let F := mkConst (base ++ key ++ L.code ++ `functions); let W := mkConst (base ++ key ++ L.code ++ `world)
  let bad := L.badArg.2 W
  let taken (known : Array Expr) := mkApp2 (mkConst L.taken.2) F known[1]!
  let thms ← Backend.Text.prove
    { code := L.code, lang := L.lang, val := ``Dyn.Val, holds := L.holds, world := ``Dyn.W, worldOk := ``Dyn.W.okTypes, fn := mkConst ``Fun
      textOk := L.textOk, wrapped := (``Tree.areWrappers, ``Tree.areWrappers.head, ``Tree.areWrappers.tail, L.wrappedOk), real := some L.realOk }
    { fns := .of w.fns, world := mkAppN (mkConst ``Tree.world) #[sp, words, types, fns, sigs], sigs := .of w.sigs
      known := [(`cx, mkForall `u .default (mkConst ``Unit') (mkForall `f .default str (mkConst ``Tree.Cx)), mkAppN (mkConst ``Tree.unit) #[sp, words, types, sigs]),
        (`cs, toTypeExpr (List Cls), toExpr found.classes)]
      agrees := fun known F => mkAppN (mkConst ``Tree.fnAgrees) #[mkConst L.wr.2, mkConst L.how.2, bad, known[0]!, F]
      files := found.units, functions := toExpr found.own
      calls := found.calls.map fun (p, n, ts) => (n, p, toExpr (p, n, ts), #[mkStrLit p, mkStrLit n, toExpr ts]), callsT := toTypeExpr (String × String × List Ty)
      callsWith := fun known _ => #[bad, taken known], callsAsk := [`hW, `hN, `hD, `cs]
      facts := fun known hW => [(`hB, mkAppN (mkConst ``Tree.unit_bases) #[mkConst L.hold, sp, words, types, fns, sigs, taken known, hW, toExpr found.units, yes]), (`hC, mkAppN (mkConst ``Tree.unit_sigs) #[sp, words, types, fns, sigs]),
        (`hD, yes), (`hN, mkApp4 (mkConst ``Names.nodup_of) (taken known) (toExpr ((L.taken.1 found.own found.classes).map (·.toList))) (rflOf (toTypeExpr (List String)) (taken known)) (rflOf (mkConst ``Bool) (mkConst ``Bool.true)))] }
    cfg base (base ++ key) st roots
  return (thms, Backend.Text.missing L.code w.fns st pub thms (found.calls.map fun (p, n, _) => (p, n)))

end Leanto.Backend.Dyn.Text
