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
open Check.Read (X S Fun Tok Word)

deriving instance ToExpr for Cls

/-! ## The program that a file is compared with -/

/-- The names of the variables of `f`, whose types are those of `ts`: none is in `used`. -/
def localsOf (types : List (String × Data)) (c : Dyn.Tree.Cx) (used : List String) (f : JFn) (ts : List Ty) : List (String × String × Ty) :=
  let ps := f.params.zip ts
  (ps ++ Dyn.Tree.scan Tree.how types { c with vars := ps.map fun (x, t) => (x, x, t) } f.body).foldl (init := []) fun ls (x, t) =>
    if ls.any (·.1 == x) then ls else ls ++ [(x, freeName (used ++ (ls.map (·.2.1)).reverse) (safe x), t)]

/-- What a file was found to be, against the program that it is the code of. -/
structure Found where
  own : List Fun := []
  classes : List Cls := []
  /-- what the names in the file are, those of other files by their classes -/
  world : Check.World
  /-- the file, and those whose methods it calls -/
  units : List Unit' := []
  spelling : Spelling := ⟨[], .of [], .of []⟩
  /-- the names of the constructors that hold nothing -/
  words : List (String × String) := []
  /-- the methods that the host calls and that only call another: that one, and the types of the arguments -/
  calls : List (String × String × List Ty) := []
  /-- what isn't written as the proofs say -/
  not : List String

/-- The names that no variable of a file has. -/
def usedIn (w : Check.World) (pub : List (String × String)) : List String := notVars (w.fns.map (·.2) ++ pub.map (·.2))
/-- `pub`: the names under which the exported functions are called. `at_`: the file's class, with its package. -/
def lookAt (at_ text : String) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) (deps : List Dep := []) : Found :=
  let P : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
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
  let mine := main.fns.map (·.name)
  let all := main.fns ++ read.flatMap (·.2.fns)
  let classes := Tree.rtClasses ++ main.classes ++ read.flatMap (·.2.classes)
  let where_ := whereIs (all.map (·.name))
  let units := deps.flatMap (·.units P st.plain.toList (fun p => ((read.lookup p).map (·.fns.map (·.name))).getD []) where_ (fun p x => File.pathed (((theirs.lookup p).map (·.as)).getD "?") x))
  let direct := deps.flatMap fun d => ((units.lookup d.path).map (·.fns.list)).getD []
  let here := w.fns.filter fun (_, n) => mine.contains n
  let fns := here ++ direct.filter fun (f, _) => (here.lookup f).isNone
  let units := { own := places where_ mine, fns := .of fns, used := usedIn w pub } :: (units.foldl (fun us u => if us.any (·.1 == u.1) then us else us ++ [u]) []).map (·.2)
  -- a type that another file has goes by that file's
  let types := (Dyn.Tree.optional w.types).map fun (l, d) =>
    -- (a record of an interface has its types by the file's class)
    let d := if d.base.startsWith (parts.outer ++ ".") then { d with base := (d.base.drop (parts.outer.length + 1)).toString } else d
    if d.base.startsWith "Rt." || (File.types parts).contains d.base then (l, d) else
    match theirs.find? fun (_, f) => (File.types f.has).contains d.base with
    | some (_, f) => (l, { d with base := File.pathed f.as d.base }) | none => (l, d)
  let w := { w with types, fns, variant := fun k => "." ++ upperName k }
  let sp := { spelling w js id with vars := [] }
  let words := ((w.types.flatMap fun (_, d) => if d.shape == .enum then d.ctors.map (·.1) else []).eraseDups.map fun k => (k, constant k)).filter fun (k, s) => k != s
  let types := Table.of w.types; let sigs := Table.of w.sigs; let wt := Table.of words
  let W := Dyn.Tree.world sp wt types (.of w.fns) sigs
  let taken := (Tree.taken all classes).eraseDups
  let no : Table Unit := .of (taken.map (·, ()))
  let units := units.map fun u => { u with no, vars := .of ((u.fns.list.filter (u.own.has ·.2)).filterMap fun (f, _) => do
    return (f, localsOf w.types (Dyn.Tree.unit sp wt types sigs u f) u.used (← js.lookup f) (← w.sigs.lookup f).1)) }
  let bad := Tree.badArg W true
  let calls := pub.filterMap fun (f, p) => do
    let t := (st.twins.lookup f).getD f
    let n ← w.fns.lookup t; let (ts, _) ← w.sigs.lookup t
    if n != p && Dyn.Tree.isWrapper bad taken all p n ts then some (p, n, ts) else none
  let known := w.fns.map (·.2) ++ calls.map (·.1)
  { own := all, classes, world := w, units, spelling := sp, words, calls
    not := main.not ++ read.flatMap (·.2.not) ++ twice (parts.path :: theirs.map (·.2.has.path)) ++
      ((P.filter fun p => !fnWritten cfg (Dyn.Tree.fnAgrees Tree.wr Tree.how bad (Dyn.Tree.unit sp wt types sigs) all) units p).map (·.1)) ++
      -- a function that the file has no name for, though one of it calls it: of an exported one alone it is asked here
      ((pub.filter fun (f, _) => (w.fns.lookup f).isNone).map (·.1)) ++
      ((pub.filter fun (f, p) => !(parts.fns.any fun m => m.shown && m.fn.name == p) || (w.fns.lookup f != some p && !calls.any (·.1 == p))).map fun (_, p) => s!"{p}, as the host calls it") ++
      -- a function that is none of the program's
      mine.filter (!known.contains ·) ++ twice (Tree.taken all classes) ++
      ((w.types.filter fun (l, d) => !W.okData l d).map fun (l, _) => s!"the type {l}") ++
      (w.types.flatMap fun (_, d) => (Dyn.Tree.classesOf W d).filterMap fun (f, fs) => if Tree.classOk W classes d f fs then none else some s!"the class {f}") }

/-- What the printer was given. -/
def worldOf (st : St) (roots : List Name) (outer : String) : MetaM (Option Check.World) := do
  let seen ← IO.mkRef (none : Option Check.World)
  discard <| moduleText st roots outer (look := fun w _ _ _ => seen.set (some w))
  seen.get
/-- Proves the theorems of the roots, about the file's methods: their names, and what of the file is not as the proofs say. -/
def proveText (text : String) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (pub : List (String × String)) (key : Name := .anonymous) (deps : List Dep := []) (at_ : String := "gen.P") : MetaM (List Name × List String) := do
  let some js := toJS cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Java"
  let some w ← worldOf st pubRoots ((at_.splitOn ".").getLastD "") | return ([], ["no functions"])
  let found := lookAt at_ text cfg st w js pub deps
  unless found.not.isEmpty do return ([], found.not)
  let w := found.world
  let sp := toExpr found.spelling; let types := toExpr (Table.of w.types); let sigs := toExpr (Table.of w.sigs); let fns := toExpr (Table.of w.fns)
  let words := toExpr (Table.of found.words); let str := mkConst ``String; let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let hold := mkConst ``Model.javaHold
  let F := mkConst (base ++ key ++ `java ++ `functions); let W := mkConst (base ++ key ++ `java ++ `world)
  let bad := mkApp2 (mkConst ``Tree.badArg) W (mkConst ``Bool.true)
  let taken (known : Array Expr) := mkApp2 (mkConst ``Tree.taken) F known[1]!
  let thms ← Text.prove
    { code := `java, lang := ``javaLang, val := ``Dyn.Val, holds := ``Tree.holds, world := ``Dyn.W, worldOk := ``Dyn.W.okTypes, fn := mkConst ``Fun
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
  return (thms, Text.missing `java w.fns st pub thms (found.calls.map fun (p, n, _) => (p, n)))

end Leanto.Backend.Java
