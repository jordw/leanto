import Leanto.Backend.Rust.RustPrint
import Leanto.Backend.Rust.RustReal
import Leanto.Backend.Rust.RustQuote
import Leanto.Backend.Text
import Leanto.Backend.Idents
/-!
# The theorem of each exported function, from Lean to the Rust file

`proveFile` has the kernel compare the functions of a generated file with those that the proofs are about (RustFile.lean). The theorem
`f.rust.file` is then about the functions of the file, which its text is written from (RustSyntax.lean), with those that were read from rt.rs and
num.rs (RustReal.lean).
-/
namespace Leanto.Backend.Rust
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data)
open Leanto.Backend.Tree Leanto.Backend.Text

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
mutual
/-- With `f` of what each `let` says of its type. -/
partial def RE.types (f : Ast.Ty → Option Ast.Ty) : RE → RE
  | .un o e => .un o (e.types f) | .bin o a b => .bin o (a.types f) (b.types f) | .cast e t => .cast (e.types f) t
  | .call g es => .call (g.types f) (es.map (·.types f)) | .method e m es => .method (e.types f) m (es.map (·.types f))
  | .field e g => .field (e.types f) g | .index e i => .index (e.types f) (i.types f) | .tuple es => .tuple (es.map (·.types f))
  | .struct p fs b => .struct p (fs.map fun (g, e) => (g, e.types f)) (b.map (·.types f)) | .isMatch e ps => .isMatch (e.types f) ps
  | .ifE q a b => .ifE (q.types f) (a.types f) (b.map (·.types f)) | .ifLet p e a b => .ifLet p (e.types f) (a.types f) (b.map (·.types f))
  | .matchE e as => .matchE (e.types f) (as.map fun (ps, e) => (ps, e.types f)) | .block b => .block (b.types f) | .ret e => .ret (e.types f) | e => e
partial def St.types (f : Ast.Ty → Option Ast.Ty) : St → St
  | .letS x t e => .letS x (t.bind f) (e.map (·.types f)) | .letElse p e b => .letElse p (e.types f) (b.types f)
  | .assign x e => .assign x (e.types f) | .run e => .run (e.types f)
partial def B.types (f : Ast.Ty → Option Ast.Ty) : B → B | .mk ss e => .mk (ss.map (·.types f)) (e.map (·.types f))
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
/-- The functions of a file, by their paths, and those with a variable that has the name of a function of the file. -/
def linked (files : List (List String)) (at_ : List String) (f : RsFile) : List Read.Fn × List String :=
  let own := f.functions
  let names := own.map (·.name)
  let g := resolve files at_ (names ++ f.types)
  (own.map fun f => { f with name := joined (at_ ++ [f.name]), body := f.body.rename g },
    (own.filter fun f => (f.params ++ f.body.names).any names.contains).map (·.name))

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

/-- `pub`: the names under which the exported functions are called; `free`: the items that free values. -/
def lookAt (f : RsFile) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) (deps : List Dep := [])
    (free : List Ast.Item := []) : Found :=
  let P : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let deps' := allOf deps
  let files := deps'.map (·.path.splitOn "::")
  let (own, hidden) := linked files [] f
  let theirs := deps'.map fun d => match d.source with
    | .rs g => let (fns, hidden) := linked files (d.path.splitOn "::") g; (d.path, fns, hidden ++ g.odd)
    | _ => (d.path, [], [s!"{d.path}, which is no tree"])
  let mine := own.map (·.name)
  let all := own ++ theirs.flatMap (·.2.1)
  let (fns, units) := unitsOf P st deps w.fns mine (theirs.map fun (p, fs, _) => (p, fs.map (·.name))) (fun p x => joined [p, x]) (keywords ++ w.fns.map (·.2) ++ w.used)
  let w := { w with fns }
  let sp := spelling w js safe ["value"]
  let calls := st.twins.filterMap fun (f, t) => match pub.lookup f, w.fns.lookup t, w.sigs.lookup t with
    | some p, some n, some (ts, r) => if Tree.isWrapper all ts r p n then some (p, n, ts, r) else none
    | _, _, _ => none
  let known := w.fns.map (·.2) ++ calls.map (·.1)
  let lines (items : List Ast.Item) : List (List String) := items.map (·.lines)
  { own := all, world := w, units, spelling := sp, calls
    not := f.odd ++ hidden ++ theirs.flatMap (·.2.2) ++ ((st.fns.toList.filter fun f => !fnWritten cfg (Tree.fnAgrees (Tree.unit sp (.of w.types) (.of w.sigs)) all) units (f.name, f.params, f.code)).map (·.name)) ++
      -- a function that the file has no name for, though one of it calls it: of an exported one alone it is asked here
      ((pub.filter fun (f, _) => (w.fns.lookup f).isNone).map (·.1)) ++
      ((pub.filter fun (f, p) => w.fns.lookup f != some p && !calls.any (·.1 == p)).map fun (_, p) => s!"{p}, as the host calls it") ++
      -- a function that is none of the program's
      ((own.map (·.name)).filter (!known.contains ·)) ++
      -- two of one name, and a type that has the name of one of Rust's
      twice (own.map (·.name)) ++ twice f.types ++ f.types.filter (reservedTypes.contains ·) ++
      -- what frees values is what it should be (RustFree.lean)
      (if lines (f.items.filterMap fun | .free i => some i | _ => none) == lines free then [] else ["what frees a value"]) ++
      (if (Tree.world sp (.of w.types) (.of w.fns) (.of w.sigs)).ok then [] else ["the types"]) }

/-- What of the text of `f` doesn't read as `f`. -/
def misread (f : RsFile) : List String :=
  -- (a reader says of a type only whether it is a number's)
  let plain : Read.B → Read.B := Read.B.types fun t => if Model.number (some t) == "" then none else some t
  f.items.filterMap fun
    | .fn g => match Read.readFn { g with doc := [] }.text with
      | .ok h => if h.name == g.fn.name && h.params == g.fn.params && h.loop == g.fn.loop && (plain h.body).lines == (plain g.fn.body).lines then none else some s!"{g.fn.name}, as it is read"
      | .error e => some s!"{g.fn.name}: {e}"
    | _ => none

/-- What the printer was given. -/
def worldOf (st : St) (roots : List Name) (L : Links := {}) : MetaM (Option Check.World) := do
  let seen ← IO.mkRef (none : Option Check.World)
  discard <| moduleText st roots (fun w _ _ _ => seen.set (some w)) L
  seen.get
/-- Proves the theorems of the roots, about the file's functions: their names, and what of the file is not as the proofs say. -/
def proveFile (f : RsFile) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (pub : List (String × String)) (key : Name := .anonymous) (deps : List Dep := []) (look := false) (L : Links := {}) : MetaM (List Name × List String) := do
  let t0 ← IO.monoMsNow
  let some js := toJS cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Rust"
  let some w ← worldOf st pubRoots L | return ([], ["no functions"])
  let mirrors := (← plan st pubRoots "Rust" (Rust.cfgOf st)).mirrorNames
  let (free, _) ← freeing L st mirrors
  let found := lookAt f cfg st w js pub deps free
  let found := { found with not := found.not ++ misread f }
  let w := found.world
  smallLog s!"rust: compared in {(← IO.monoMsNow) - t0} ms"
  if look || !found.not.isEmpty then return ([], found.not)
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
