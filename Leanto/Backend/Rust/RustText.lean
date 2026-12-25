import Leanto.Backend.Rust.RustPrint
import Leanto.Backend.Rust.RustReal
import Leanto.Backend.Rust.RustQuote
import Leanto.Backend.Text
/-!
# The theorem of each exported function, from Lean to the Rust file

`proveText` reads the text of a generated file and has the kernel compare its functions with those that the proofs are about
(RustFile.lean). The theorem `f.rust.file` is then about the functions that the text reads as, with those that were read from rt.rs and
num.rs (RustReal.lean).
-/
namespace Leanto.Backend.Rust
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data)
open Leanto.Backend.Tree Leanto.Backend.Text

/-! ## What the text of a file is made of -/

inductive Part where
  | function (text : String) | import_ (line : String) | type (name : String)
  /-- one of the items that free values (RustFree.lean), by its place among those that the file is to have -/
  | free (i : Nat)
  /-- anything else, which is code outside of a function -/
  | stray (line : String)
def allowLine : String := "#![allow(clippy::manual_map, clippy::question_mark, clippy::manual_range_contains, clippy::type_complexity, clippy::int_plus_one, clippy::if_same_then_else, clippy::let_and_return, non_snake_case)]"
/-- The parts, in order. gen writes each at the start of a line, and ends it with a line that is `}`. `free`: the items that
free values, each of which is read where all of its lines are there as they are, and nowhere else. -/
partial def parts (text : String) (free : List (List String) := []) : List Part :=
  let rec go : List String → List Part
    | [] => []
    | l :: ls =>
      match free.findIdx? fun item => !item.isEmpty && item.isPrefixOf (l :: ls) with
      | some i => .free i :: go (ls.drop ((free[i]!).length - 1))
      | none =>
      let to (k : List String → Part) : List Part := match ls.findIdx? (· == "}") with
        | some i => k (l :: ls.take (i + 1)) :: go (ls.drop (i + 1))
        | none => .stray l :: go ls
      -- (a carriage return is no end of a line in Rust, and is in no line that gen writes)
      if l.contains '\r' then .stray l :: go ls
      else if l.isEmpty || l.startsWith "//" || l == allowLine then go ls
      else if l.startsWith "#[derive(" && l.endsWith ")]" && ((ls.headD "").startsWith "pub struct " || (ls.headD "").startsWith "pub enum ") then go ls
      else if l.startsWith "use " then .import_ l :: go ls
      else if l.startsWith "pub fn " || l.startsWith "fn " then to fun ls => .function ("\n".intercalate ls)
      else if (l.startsWith "pub struct " || l.startsWith "pub enum ") && l.endsWith "{" then
        to fun ls =>
          let inside := "".intercalate (ls.drop 1)
          if inside.any (['=', '"', '!', '#', ';', '\''].contains ·) then .stray l
          else .type (String.ofList ((((l.splitOn " ")[2]?).getD "").toList.takeWhile fun c => c.isAlphanum || c == '_'))
      else .stray l :: go ls
  go (text.splitOn "\n")

/-- `use` of the runtime alone, and of nothing that isn't written just so. -/
def isRuntime (l : String) : Bool := l == "use crate::rt;" ||
  (l.startsWith "use crate::rt::{" && l.endsWith "};" && (((l.drop 16).dropEnd 2).toString.splitOn ", ").all (["self", "Int", "Nat"].contains ·))

/-- The functions that can be read, and the texts of the others. -/
def readFunctions (text : String) (free : List (List String) := []) : List Read.Fn × List String :=
  (parts text free).foldr (init := ([], [])) fun p (fs, no) => match p with
    | .function t => match Read.readFn t with | .ok f => (f :: fs, no) | .error _ => (fs, (t.splitOn "\n").headD "" :: no)
    | _ => (fs, no)

/-! ## The files of a crate

A file names what another has by its path, `crate::a::b::f`. Here each function and type of an imported file has that path as its
name, there and where it is used, so a crate's functions are one module's. -/

def joined (p : List String) : String := "::".intercalate p

/-- What a path in a file names: `files` has the paths of the imported files, `own` what this file has, whose path is `at_`. -/
def resolve (files : List (List String)) (at_ : List String) (own : List String) (p : List String) : List String :=
  -- (of two that fit, the longer)
  match (files.filter fun f => f.isPrefixOf p && f.length < p.length).mergeSort (fun a b => b.length ≤ a.length) with
  | f :: _ => joined (p.take (f.length + 1)) :: p.drop (f.length + 1)
  | [] => match p with
    | x :: rest => if !at_.isEmpty && own.contains x then joined (at_ ++ [x]) :: rest else p
    | [] => []
namespace Read
section
variable (g : List String → List String)
def Pat.rename : Pat → Pat
  | .wild => .wild | .path p => .path (g p) | .struct p fs m => .struct (g p) fs m | .tuple p x => .tuple (g p) x
mutual
partial def RE.rename : RE → RE
  | .path p => .path (g p) | .un o e => .un o e.rename | .bin o a b => .bin o a.rename b.rename | .cast e t => .cast e.rename t
  | .call f es => .call f.rename (es.map (·.rename)) | .method e m es => .method e.rename m (es.map (·.rename))
  | .field e f => .field e.rename f | .index e i => .index e.rename i.rename | .tuple es => .tuple (es.map (·.rename))
  | .struct p fs b => .struct (g p) (fs.map fun (f, e) => (f, e.rename)) (b.map (·.rename))
  | .isMatch e ps => .isMatch e.rename (ps.map (·.rename g))
  | .ifE q a b => .ifE q.rename a.rename (b.map (·.rename)) | .ifLet p e a b => .ifLet (p.rename g) e.rename a.rename (b.map (·.rename))
  | .matchE e as => .matchE e.rename (as.map fun (ps, e) => (ps.map (·.rename g), e.rename))
  | .block b => .block b.rename | .ret e => .ret e.rename
  | .int n w => .int n w | .chr n => .chr n | .str s => .str s | .unreachable => .unreachable | .cont => .cont
partial def St.rename : St → St
  | .letS x t e => .letS x t (e.map (·.rename)) | .letElse p e b => .letElse (p.rename g) e.rename b.rename
  | .assign x e => .assign x e.rename | .run e => .run e.rename
partial def B.rename : B → B | .mk ss e => .mk (ss.map (·.rename)) (e.map (·.rename))
end
end
def Pat.names : Pat → List String | .struct _ fs _ => fs.map (·.2) | .tuple _ (some x) => [x] | _ => []
mutual
/-- The variables that a function declares. -/
partial def RE.names : RE → List String
  | .un _ e | .cast e _ | .field e _ | .ret e | .isMatch e _ => e.names | .bin _ a b | .index a b => a.names ++ b.names
  | .call f es => f.names ++ es.flatMap (·.names) | .method e _ es => e.names ++ es.flatMap (·.names) | .tuple es => es.flatMap (·.names)
  | .struct _ fs b => fs.flatMap (·.2.names) ++ ((b.map (·.names)).getD [])
  | .ifE q a b => q.names ++ a.names ++ ((b.map (·.names)).getD []) | .ifLet p e a b => p.names ++ e.names ++ a.names ++ ((b.map (·.names)).getD [])
  | .matchE e as => e.names ++ as.flatMap fun (ps, e) => ps.flatMap Pat.names ++ e.names
  | .block b => b.names | _ => []
partial def St.names : St → List String
  | .letS x _ e => x :: ((e.map (·.names)).getD []) | .letElse p e b => p.names ++ e.names ++ b.names | .assign _ e | .run e => e.names
partial def B.names : B → List String | .mk ss e => ss.flatMap (·.names) ++ ((e.map (·.names)).getD [])
end
end Read
/-- The names of the types that a file declares. -/
def typesIn (text : String) : List String := (parts text).filterMap fun | .type n => some n | _ => none
/-- The functions of a file, by their paths; not one with a variable that has the name of a function of the file. -/
def linked (files : List (List String)) (at_ : List String) (text : String) (free : List (List String) := []) : List Read.Fn × List String :=
  let (own, unread) := readFunctions text free
  let names := own.map (·.name)
  let g := resolve files at_ (names ++ typesIn text)
  let (ok, no) := own.partition fun f => !(f.params ++ f.body.names).any names.contains
  (ok.map fun f => { f with name := joined (at_ ++ [f.name]), body := f.body.rename g }, unread ++ no.map (·.name))

/-! ## The program that it is compared with -/

/-- What a file was found to be, against the program that it is the code of. -/
structure Found where
  own : List Read.Fn
  /-- what the names in the file are, those of what it imports by their paths -/
  world : Check.World
  /-- the file, and those that it imports -/
  units : List Unit'
  spelling : Spelling
  /-- the twins, by the functions that call them: the function, its twin, and the twin's types -/
  calls : List (String × String × List Ty × Ty)
  /-- what isn't written as the proofs say -/
  not : List String

/-- `line` with each of the words that `names` has replaced, as gen points a file at what another declares. -/
def pointed (names : List (String × String)) (line : String) : String :=
  if names.isEmpty then line else
  let inWord (c : Char) := c.isAlphanum || c == '_'
  let rec go (word : List Char) : List Char → List Char
    | [] => done word
    | c :: r => if inWord c then go (c :: word) r else done word ++ c :: go [] r
  String.ofList (go [] line.toList)
where done (word : List Char) : List Char :=
  let w := String.ofList word.reverse
  ((names.lookup w).getD w).toList

/-- `pub`: the names under which the exported functions are called; `free`: the items that free values, with the types
under the names that this file declares them by. -/
def readFile (text : String) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) (deps : List Dep := [])
    (free : List (List String) := []) : Found :=
  let P : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let deps' := allOf deps
  let files := deps'.map (·.path.splitOn "::")
  let theirs0 := deps'.map fun d => (d.path, typesIn d.text)
  let imported : List (String × String) := theirs0.flatMap fun (p, ts) =>
    (ts.filter (!(typesIn text).contains ·)).map fun n => (n, joined [p, n])
  let free := free.map (·.map (pointed imported))
  let (own, unread) := linked files [] text free
  let theirs := deps'.map fun d => (d.path, (linked files (d.path.splitOn "::") d.text).1, typesIn d.text)
  let mine := own.map (·.name)
  let all := own ++ theirs.flatMap (·.2.1)
  let at_ := whereIs (all.map (·.name))
  let units := deps.flatMap (·.units P st.plain.toList (fun p => ((theirs.lookup p).map fun (fs, _) => fs.map (·.name)).getD []) at_ fun p x => joined [p, x])
  let direct := deps.flatMap fun d => ((units.lookup d.path).map (·.fns.list)).getD []
  let here := w.fns.filter fun (_, n) => mine.contains n
  let fns := here ++ direct.filter fun (f, _) => (here.lookup f).isNone
  let units := { own := places at_ mine, fns := .of fns, used := keywords ++ w.fns.map (·.2) ++ w.used } :: (units.foldl (fun us u => if us.any (·.1 == u.1) then us else us ++ [u]) []).map (·.2)
  -- a type that another file has goes by its path
  let types := typesIn text
  let types := w.types.map fun (l, d) => if types.contains d.base then (l, d) else match theirs.find? (·.2.2.contains d.base) with
    | some (p, _) => (l, { d with base := joined [p, d.base] }) | none => (l, d)
  let w := { w with types, fns }
  let sp := spelling w js safe ["value"]
  let calls := st.twins.filterMap fun (f, t) => match pub.lookup f, w.fns.lookup t, w.sigs.lookup t with
    | some p, some n, some (ts, r) => if Tree.isWrapper all ts r p n then some (p, n, ts, r) else none
    | _, _, _ => none
  let known := w.fns.map (·.2) ++ calls.map (·.1)
  let ps := parts text free
  let types := ps.filterMap fun | .type n => some n | _ => none
  let found := ps.filterMap fun | .free i => some i | _ => none
  { own := all, world := w, units, spelling := sp, calls
    not := unread ++ ((st.fns.toList.filter fun f => !fnWritten cfg (Tree.fnAgrees (Tree.unit sp (.of w.types) (.of w.sigs)) all) units (f.name, f.params, f.code)).map (·.name)) ++
      -- a function that the file has no name for, though one of it calls it: of an exported one alone it is asked here
      ((pub.filter fun (f, _) => (w.fns.lookup f).isNone).map (·.1)) ++
      ((pub.filter fun (f, p) => w.fns.lookup f != some p && !calls.any (·.1 == p)).map fun (_, p) => s!"{p}, as the host calls it") ++
      -- a function that is none of the program's
      ((own.map (·.name)).filter (!known.contains ·)) ++
      -- two of one name, a type that has the name of one of Rust's, and code that is in no function
      twice (own.map (·.name)) ++ twice types ++ types.filter (reservedTypes.contains ·) ++
      ps.filterMap (fun | .stray l => some l | .import_ l => if isRuntime l then none else some l | _ => none) ++
      twice (ps.filterMap fun | .import_ l => some l | _ => none) ++
      -- each item that frees values, once
      (free.zipIdx.filterMap fun (item, i) => if found.count i == 1 then none else
        some s!"what frees a value, {if found.contains i then "twice" else "which is not as gen writes it"}: {(item.find? fun l => !(l.startsWith "#" || l.startsWith "//")).getD ""}") ++
      (if (Tree.world sp (.of w.types) (.of w.fns) (.of w.sigs)).ok then [] else ["the types"]) }

/-- What the printer was given. -/
def worldOf (st : St) (roots : List Name) : MetaM (Option Check.World) := do
  let seen ← IO.mkRef (none : Option Check.World)
  discard <| moduleText st roots fun w _ _ _ => seen.set (some w)
  seen.get
/-- Proves the theorems of the roots, about the file's functions: their names, and what of the file is not as the proofs say. -/
def proveText (text : String) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (pub : List (String × String)) (key : Name := .anonymous) (deps : List Dep := []) : MetaM (List Name × List String) := do
  let t0 ← IO.monoMsNow
  let some js := toJS cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Rust"
  let some w ← worldOf st pubRoots | return ([], ["no functions"])
  let mirrors := (← plan st pubRoots "Rust" (Rust.cfgOf st)).mirrorNames
  let (free, _) ← freeing st mirrors
  let found := readFile text cfg st w js pub deps free
  let w := found.world
  smallLog s!"rust: read and compared in {(← IO.monoMsNow) - t0} ms"
  unless found.not.isEmpty do return ([], found.not)
  let sp := toExpr found.spelling; let types := toExpr (Table.of w.types); let sigs := toExpr (Table.of w.sigs); let fns := toExpr (Table.of w.fns)
  let thms ← Text.prove
    { code := `rust, lang := ``rustLang, val := ``Model.Val, holds := ``Tree.holds, world := ``Tree.W, worldOk := ``Tree.W.ok, fn := mkConst ``Read.Fn
      textOk := ``Tree.text_ok, wrapped := (``Tree.areWrappers, ``Tree.areWrappers.head, ``Tree.areWrappers.tail, ``Tree.wrapped_ok), real := some ``Real.real_ok }
    { fns := .of w.fns, world := mkAppN (mkConst ``Tree.world) #[sp, types, fns, sigs], sigs := .of w.sigs
      known := [(`cx, mkForall `u .default (mkConst ``Unit') (mkConst ``Tree.Cx), mkAppN (mkConst ``Tree.unit) #[sp, types, sigs])]
      agrees := fun cx F => mkApp2 (mkConst ``Tree.fnAgrees) cx[0]! F
      files := found.units, functions := toExpr found.own
      calls := found.calls.map fun (p, n, ts, r) => (n, p, toExpr (p, n, ts, r), #[mkStrLit p, mkStrLit n, toExpr ts, toExpr r]), callsT := toTypeExpr (String × String × List Ty × Ty)
      facts := fun _ hW => [(`hB, mkAppN (mkConst ``Tree.unit_bases) #[sp, types, fns, sigs, hW]),
        (`hN, differ (["Some"] ++ found.own.map (·.name)) (toExpr ["Some"]) (mkConst ``Read.Fn.name) (toExpr found.own))] }
    cfg base (base ++ key) st roots
  return (thms, [])

end Leanto.Backend.Rust
