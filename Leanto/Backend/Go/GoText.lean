import Leanto.Backend.Go.GoHost
import Leanto.Backend.Go.GoPrint
import Leanto.Backend.Go.GoRuntime
import Leanto.Backend.Check.Quote
import Leanto.Backend.Text
/-!
# The theorem of each exported function, from Lean to the Go file

`proveText` reads the text of a generated file and has the kernel compare its functions with those that the proofs are about
(GoFile.lean). The theorem `f.golang.file` is then about the functions that the text reads as, with rt.go's as the model has them.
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
/-- The name that `s` begins with. -/
def nameOf (s : String) : String := String.ofList (s.toList.takeWhile fun c => c.isAlphanum || c == '_')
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
          let xs := (ls.drop 1).dropLast.map fun l => (l.drop 1).toString
          let ok := (xs.headD "").endsWith " = iota" && ((xs.headD "").splitOn " ").length == 4 && (xs.drop 1).all fun x => nameOf x == x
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

/-! ## The packages of a program

A file calls another package's function `f` as `alias.f`: that is one word here, the package's path, `.` and `f`. -/

def named (path x : String) : String := if path.isEmpty then x else path ++ "." ++ x
/-- `alias.x` as one word, if `alias` is a package's name. -/
def join (aliases : List (String × String)) (prev : Word) : List Tok → List Tok
  | a :: d :: b :: ts => match a.w, d.w, b.w with
    | .word x, .sym ".", .word y => match if prev == .sym "." then none else aliases.lookup x with
      | some p => { a with w := .word (named p y) } :: join aliases b.w ts
      | none => a :: d :: join aliases d.w (b :: ts)
    | _, _, _ => a :: join aliases a.w (d :: b :: ts)
  | ts => ts
termination_by ts => ts.length
/-- The package `x` where `rename x` is another's: a function's names, and those of types. -/
partial def renameX (g : String → String) : X → X
  | .id x => .id (g x) | .un o e => .un o (renameX g e) | .bin o a b => .bin o (renameX g a) (renameX g b)
  | .call f es => .call (renameX g f) (es.map (renameX g)) | .mem e f => .mem (renameX g e) f | .idx e i => .idx (renameX g e) (renameX g i)
  | .dots e => .dots (renameX g e) | .obj c fs => .obj (g c) (fs.map fun (f, e) => (f, renameX g e))
  | .isA e cs y => .isA (renameX g e) (cs.map g) y | .cast t e => .cast (g t) (renameX g e) | e => e
partial def renameS (g : String → String) : S → S
  | .decl x t e => .decl x t (e.map (renameX g)) | .set x e => .set x (renameX g e) | .setF x f e => .setF x f (renameX g e)
  | .ret e => .ret (renameX g e) | .cont => .cont | .run e => .run (renameX g e)
  | .block b => .block (b.map (renameS g)) | .loop b => .loop (b.map (renameS g))
  | .ifS q a b => .ifS (renameX g q) (a.map (renameS g)) (b.map (renameS g))
  | .switch e cs d => .switch (renameX g e) (cs.map fun (ls, y, b) => (ls.map (renameX g), y, b.map (renameS g))) (d.map (·.map (renameS g)))
/-- The variables that statements declare. -/
partial def declaredIn (ss : List S) : List String := ss.flatMap fun
  | .decl x _ _ => [x] | .block b | .loop b => declaredIn b
  | .ifS q a b => (match q with | .isA _ _ (some y) => [y] | _ => []) ++ declaredIn a ++ declaredIn b
  | .switch _ cs d => cs.flatMap (fun (_, _, b) => declaredIn b) ++ declaredIn (d.getD []) | _ => []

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
  let g (x : String) : String := if names.contains x then named path x else x
  let taken := names ++ aliases.map (·.1)
  let (ok, no) := fns.partition fun f => !(f.params.map (·.1) ++ declaredIn f.body).any taken.contains
  { fns := ok.map fun f => { f with name := named path f.name, body := f.body.map (renameS g) }, names := names.map (named path)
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
  /-- the twins, by the functions that call them -/
  calls : List (String × String)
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
  let units := deps.flatMap (·.units P st.plain.toList (fun p => ((theirs.lookup p).map (·.fns.map (·.name))).getD []) at_ named)
  let direct := deps.flatMap fun d => ((units.lookup d.path).map (·.fns.list)).getD []
  let here := w.fns.filter fun (_, n) => mine.contains n
  let fns := here ++ direct.filter fun (f, _) => (here.lookup f).isNone
  let units := { own := places at_ mine, fns := .of fns, used := w.used } :: (units.foldl (fun us u => if us.any (·.1 == u.1) then us else us ++ [u]) []).map (·.2)
  let units := units.map fun u => { u with vars := .of ((u.fns.list.filter (u.own.has ·.2)).filterMap fun (f, _) => return (f, localsOf u.used (← js.lookup f) (← w.sigs.lookup f).1)) }
  -- a type that another file has goes by its path
  let types := w.types.map fun (l, d) => if d.base.startsWith "rt." || main.names.contains d.base then (l, d) else
    match theirs.find? fun (p, f) => f.names.contains (named p d.base) with
    | some (p, _) => (l, { d with base := named p d.base }) | none => (l, d)
  let w := { w with types, fns }
  let sp := spellingOf w js units
  let types := Table.of w.types; let sigs := Table.of w.sigs
  let units := units.map fun u => { u with no := .of ((Tree.world sp types u.fns sigs).reserved.eraseDups.map (·, ())) }
  let calls := st.twins.filterMap fun (f, t) => match pub.lookup f, w.fns.lookup t with
    | some p, some n => if Tree.isWrapper all p n then some (p, n) else none
    | _, _ => none
  let known := w.fns.map (·.2) ++ calls.map (·.1)
  let W := Tree.world sp types (.of w.fns) sigs
  { own := all, world := w, units, spelling := sp, calls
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
      textOk := ``Tree.text_ok, wrapped := (``Tree.areWrappers, ``Tree.areWrappers.head, ``Tree.areWrappers.tail, ``Tree.wrapped_ok) }
    { fns := .of w.fns, world := mkAppN (mkConst ``Tree.world) #[sp, types, fns, sigs], sigs := .of w.sigs
      known := [(`cx, mkForall `u .default (mkConst ``Unit') (mkForall `f .default str (mkConst ``Tree.Cx)), mkAppN (mkConst ``Tree.unit) #[sp, types, sigs])]
      agrees := fun cx F => mkApp2 (mkConst ``Tree.fnAgrees) cx[0]! F
      files := found.units, functions := toExpr found.own
      calls := found.calls.map fun (p, n) => (n, p, toExpr (p, n), #[mkStrLit p, mkStrLit n]), callsT := toTypeExpr (String × String)
      facts := fun _ hW => [(`hB, mkAppN (mkConst ``Tree.unit_bases) #[sp, types, fns, sigs, hW, toExpr found.units, yes]), (`hC, mkAppN (mkConst ``Tree.unit_sigs) #[sp, types, fns, sigs]),
        (`hN, differ (Tree.builtins ++ found.own.map (·.name)) (mkConst ``Tree.builtins) (mkConst ``Fun.name) (toExpr found.own))] }
    cfg base (base ++ key) st roots
  -- (a twin that the host has no need of isn't in the file)
  return (thms, Text.missing `golang w.fns st pub thms)

end Leanto.Backend.Go
