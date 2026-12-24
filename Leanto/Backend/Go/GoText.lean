import Leanto.Backend.Go.GoHost
import Leanto.Backend.Go.GoPrint
import Leanto.Backend.Go.GoReal
import Leanto.Backend.Check.Quote
import Leanto.Backend.Text
/-!
# The theorem of each exported function, from Lean to the Go file

`proveText` reads the text of a generated file and has the kernel compare its functions with those that the proofs are about
(GoFile.lean). The theorem `f.golang.file` is then about the functions that the text reads as, with those that were read from the files in
rt/ (GoReal.lean).
-/
namespace Leanto.Backend.Go
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree Leanto.Backend.Text
open Check.Read (X S Fun Tok Word)

/-! ## What the text of a file is made of -/

inductive Part where
  | function (text : String)
  /-- the name that the file has for a package, and the package -/
  | import_ (alias path : String)
  /-- types and constants: the names that they declare -/
  | names (ns : List String)
  /-- anything else, which is code outside of a function -/
  | stray (line : String)
/-- `a "p"`, or `"p"`. -/
def importOf (l : String) : Part := match l.splitOn "\"" with
  | [a, p, ""] => if a.isEmpty then .import_ "" p else if a.endsWith " " && nameOf a ++ " " == a then .import_ (nameOf a) p else .stray l
  | _ => .stray l
/-- The parts, in order. gen writes each at the start of a line, and ends it with a line that is `}` or `)`. -/
partial def parts (text : String) : List Part :=
  let rec go : List String → List Part
    | [] => []
    | l :: ls =>
      let to (close : String) (k : List String → Part) : List Part := match ls.findIdx? (· == close) with
        | some i => k (l :: ls.take (i + 1)) :: go (ls.drop (i + 1))
        | none => .stray l :: go ls
      -- (a carriage return is no end of a line in Go, and is in no line that gen writes; a comment without a space may be for the compiler)
      if l.contains '\r' then .stray l :: go ls
      else if l.isEmpty || l == "//" || l.startsWith "// " then go ls
      else if l.startsWith "package " && nameOf (l.drop 8).toString == l.drop 8 then go ls
      else if l.startsWith "import " then importOf (l.drop 7).toString :: go ls
      else if l == "const (" then
        -- each constant is one more than the one before
        to ")" fun ls =>
          let inside := (ls.drop 1).dropLast
          let xs := inside.map fun l => (l.drop 1).toString
          let first := match (xs.headD "").splitOn " " with | [x, t, "=", "iota"] => nameOf x == x && nameOf t == t && !t.isEmpty | _ => false
          let ok := inside.all (·.startsWith "\t") && first && (xs.drop 1).all fun x => nameOf x == x
          if ok && xs.all (fun x => !(nameOf x).isEmpty) then .names (xs.map nameOf) else .stray l
      -- `func (T) isU() {}`: that a `T` is a `U`, which the compiler checks
      else if l.startsWith "func (" then (if l.endsWith " {}" && (l.splitOn "{").length == 2 && (l.splitOn ") is").length == 2 then [] else [.stray l]) ++ go ls
      else if l.startsWith "func " then to "}" fun ls => .function ("\n".intercalate ls)
      else if l.startsWith "type " then
        let one := .names [nameOf (l.drop 5).toString]
        if l.contains '=' then .stray l :: go ls
        else if l.endsWith " struct {" then to "}" fun ls => if ("".intercalate (ls.drop 1)).any (['=', '"', '`', ';', '/'].contains ·) then .stray l else one
        else (if l.endsWith " struct{}" || (l.contains "interface{ is" && l.endsWith ") }") || l.endsWith " uint8" then one else .stray l) :: go ls
      else .stray l :: go ls
  go (text.splitOn "\n")

/-- What a file is, whose path is `path` (none: the file that is proved): its functions, the names that it declares, and what isn't as
gen writes it. `runtime`: rt.go's package. -/
structure FileOf where
  fns : List Fun
  names : List String
  not : List String
def readFile (runtime path : String) (packages : List String) (text : String) : FileOf :=
  let ps := parts text
  let imports := ps.filterMap fun | .import_ a p => some (a, p) | _ => none
  let badImports := imports.filterMap fun (a, p) =>
    if a.isEmpty && p == runtime || !a.isEmpty && a != "rt" && packages.contains p && p != runtime then none else some s!"import {a} {p}"
  let aliases := imports.filter (!·.1.isEmpty)
  let read (t : String) : Except String Fun := do
    let toks ← Check.Read.words Read.lang #[] true true 0 t.toList
    Read.fn.run' { toks := (join aliases .eof toks.toList).toArray }
  let (fns, unread) := ps.foldr (init := ([], [])) fun p (fs, no) => match p with
    | .function t => match read t with | .ok f => (f :: fs, no) | .error e => (fs, s!"{(t.splitOn "\n").headD ""}: {e}" :: no)
    | _ => (fs, no)
  let names := fns.map (·.name) ++ ps.flatMap fun | .names ns => ns | _ => []
  let g (x : String) : String := if names.contains x then pathed path x else x
  let taken := names ++ aliases.map (·.1)
  let (ok, no) := fns.partition fun f => !(f.params.map (·.1) ++ declaredIn f.body).any taken.contains
  { fns := ok.map fun f => { f with name := pathed path f.name, body := f.body.map (mapS (renameX g)) }, names := names.map (pathed path)
    not := unread ++ no.map (·.name) ++ badImports ++ twice (imports.map (·.1)) ++ twice names ++ names.filter (reserved.contains ·) ++
      ps.filterMap fun | .stray l => some l | _ => none }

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
def lookAt (runtime text : String) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) (deps : List Dep := []) : Found :=
  let P : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let deps' := allOf deps
  let packages := deps'.map (·.path)
  let main := readFile runtime "" packages text
  let theirs := deps'.map fun d => (d.path, readFile runtime d.path packages d.text)
  let mine := main.fns.map (·.name)
  let all := main.fns ++ theirs.flatMap (·.2.fns)
  let at_ := whereIs (all.map (·.name))
  let units := deps.flatMap (·.units P st.plain.toList (fun p => ((theirs.lookup p).map (·.fns.map (·.name))).getD []) at_ pathed)
  let direct := deps.flatMap fun d => ((units.lookup d.path).map (·.fns.list)).getD []
  let here := w.fns.filter fun (_, n) => mine.contains n
  let fns := here ++ direct.filter fun (f, _) => (here.lookup f).isNone
  let units := { own := places at_ mine, fns := .of fns, used := w.used } :: (units.foldl (fun us u => if us.any (·.1 == u.1) then us else us ++ [u]) []).map (·.2)
  let units := units.map fun u => { u with vars := .of ((u.fns.list.filter (u.own.has ·.2)).filterMap fun (f, _) => return (f, localsOf u.used (← js.lookup f) (← w.sigs.lookup f).1)) }
  -- a type that another file has goes by its path
  let types := w.types.map fun (l, d) => if d.base.startsWith "rt." || main.names.contains d.base then (l, d) else
    match theirs.find? fun (p, f) => f.names.contains (pathed p d.base) with
    | some (p, _) => (l, { d with base := pathed p d.base }) | none => (l, d)
  let w := { w with types, fns }
  let sp := spellingOf w js units
  let types := Table.of w.types; let sigs := Table.of w.sigs
  let units := units.map fun u => { u with no := .of ((Tree.world sp types u.fns sigs).reserved.eraseDups.map (·, ())) }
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
      ((w.types.filter fun (l, d) => !W.okData l d).map fun (l, _) => s!"the type {l}") ++ (Tree.builtins.filter fun b => at_.has b) }

/-- What the printer was given. -/
def worldOf (st : St) (roots : List Name) : MetaM (Option Check.World) := do
  let seen ← IO.mkRef (none : Option Check.World)
  discard <| moduleText st roots "p" (look := fun w _ _ _ => seen.set (some w))
  seen.get
/-- Proves the theorems of the roots, about the file's functions: their names, and what of the file is not as the proofs say. -/
def proveText (text : String) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (pub : List (String × String)) (key : Name := .anonymous) (deps : List Dep := []) (runtime : String := "leanto/rt") : MetaM (List Name × List String) := do
  let some js := toJS cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Go"
  let some w ← worldOf st pubRoots | return ([], ["no functions"])
  let found := lookAt runtime text cfg st w js pub deps
  unless found.not.isEmpty do return ([], found.not)
  let w := found.world
  let sp := toExpr found.spelling; let types := toExpr (Table.of w.types); let sigs := toExpr (Table.of w.sigs); let fns := toExpr (Table.of w.fns)
  let str := mkConst ``String; let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let thms ← Text.prove
    { code := `golang, lang := ``goLang, val := ``Model.Val, holds := ``Tree.holds, world := ``Tree.W, worldOk := ``Tree.W.ok, fn := mkConst ``Fun
      textOk := ``Tree.text_ok, wrapped := (``Tree.areWrappers, ``Tree.areWrappers.head, ``Tree.areWrappers.tail, ``Tree.wrapped_ok), real := some ``Real.real_ok }
    { fns := .of w.fns, world := mkAppN (mkConst ``Tree.world) #[sp, types, fns, sigs], sigs := .of w.sigs
      known := [(`T, toTypeExpr Tree.Checkers, toExpr found.checkers), (`cx, mkForall `u .default (mkConst ``Unit') (mkForall `f .default str (mkConst ``Tree.Cx)), mkAppN (mkConst ``Tree.unit) #[sp, types, sigs])]
      agrees := fun known F => mkApp2 (mkConst ``Tree.fnAgrees) known[1]! F
      files := found.units, functions := toExpr found.own
      calls := found.calls.map fun (p, n, ts) => (n, p, toExpr (p, n, ts), #[mkStrLit p, mkStrLit n, toExpr ts]), callsT := toTypeExpr (String × String × List Ty)
      callsWith := fun known W => #[W, known[0]!], callsAsk := [`hW, `hN, `T], callsKnow := [`T]
      facts := fun _ hW => [(`hB, mkAppN (mkConst ``Tree.unit_bases) #[sp, types, fns, sigs, hW, toExpr found.units, yes]), (`hC, mkAppN (mkConst ``Tree.unit_sigs) #[sp, types, fns, sigs]),
        (`hN, differ (Tree.builtins ++ found.own.map (·.name)) (mkConst ``Tree.builtins) (mkConst ``Fun.name) (toExpr found.own))] }
    cfg base (base ++ key) st roots
  -- (a twin that the host has no need of isn't in the file)
  return (thms, Text.missing `golang w.fns st pub thms (found.calls.map fun (p, n, _) => (p, n)))

end Leanto.Backend.Go
