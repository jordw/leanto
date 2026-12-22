import Leanto.Backend.Rust.RustHost
import Leanto.Backend.Rust.RustPrint
import Leanto.Backend.Rust.RustRuntime
import Leanto.Backend.Rust.RustQuote
/-!
# The theorem of each exported function, from Lean to the Rust file

`proveText` reads the text of a generated file and has the kernel compare its functions with those that the proofs are about
(RustFile.lean). The theorem `f.rust.file` is then about the functions that the text reads as, with rt.rs's as the model has them.
-/
namespace Leanto.Backend.Rust
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data)
open Leanto.Backend.Tree

/-! ## What the text of a file is made of -/

deriving instance ToExpr for Shape
deriving instance ToExpr for Leanto.Backend.Go.Kind
deriving instance ToExpr for Data
deriving instance ToExpr for Tree.Spelling
deriving instance ToExpr for Tree.Unit'

inductive Part where
  | function (text : String) | import_ (line : String) | type (name : String)
  /-- anything else, which is code outside of a function -/
  | stray (line : String)
def allowLine : String := "#![allow(clippy::manual_map, clippy::question_mark, clippy::manual_range_contains, clippy::type_complexity, clippy::int_plus_one, clippy::if_same_then_else, non_snake_case)]"
/-- The parts, in order. gen writes each at the start of a line, and ends it with a line that is `}`. -/
partial def parts (text : String) : List Part :=
  let rec go : List String → List Part
    | [] => []
    | l :: ls =>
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
def readFunctions (text : String) : List Read.Fn × List String :=
  (parts text).foldr (init := ([], [])) fun p (fs, no) => match p with
    | .function t => match Read.readFn t with | .ok f => (f :: fs, no) | .error _ => (fs, (t.splitOn "\n").headD "" :: no)
    | _ => (fs, no)

/-! ## The files of a crate

A file names what another has by its path, `crate::a::b::f`. Here each function and type of an imported file has that path as its
name, there and where it is used, so a crate's functions are one module's. -/

/-- A file that a file imports, as gen wrote it: its path, its text, the names there of the Lean functions that it has, what each
function there calls, in order, the names that no variable there was given, and what the file imports itself. -/
inductive Dep where
  | mk (path : List String) (text : String) (names : List (Name × String)) (calls : List (String × List String)) (used : List String) (deps : List Dep)
  deriving Inhabited
def Dep.path : Dep → List String | .mk p .. => p
partial def Dep.all (d : Dep) : List Dep := match d with | .mk _ _ _ _ _ ds => d :: ds.flatMap Dep.all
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
def linked (files : List (List String)) (at_ : List String) (text : String) : List Read.Fn × List String :=
  let (own, unread) := readFunctions text
  let names := own.map (·.name)
  let g := resolve files at_ (names ++ typesIn text)
  let (ok, no) := own.partition fun f => !(f.params ++ f.body.names).any names.contains
  (ok.map fun f => { f with name := joined (at_ ++ [f.name]), body := f.body.rename g }, unread ++ no.map (·.name))

/-- `known`, and the functions that those call: the n-th call of one, here and in the other file, is of the same function. (That
finds the names of those that have none in Lean. Whether each is right is for the check to say.) -/
partial def pairUp (P : Prog) (calls : List (String × List String)) (known : List (String × String)) : List (String × String) :=
  let new := known.flatMap fun (f, n) => match P.find? (·.1 == f), calls.lookup n with
    | some (_, _, e), some ns => let fs := callsOf e; if fs.length == ns.length then fs.zip ns else []
    | _, _ => []
  let all := new.foldl (fun all (f, n) => if (all.lookup f).isSome then all else all ++ [(f, n)]) known
  if all.length == known.length then all else pairUp P calls all
/-- An imported file's names of the program's functions, its own and those of what it imports. -/
partial def Dep.units (P : Prog) (lean : List (Name × String)) (own : List String → List String) : Dep → List (List String × Tree.Unit')
  | .mk path _ ns calls used ds =>
    let subs := ds.map (·.units P lean own)
    let have_ := own path
    let mine := (pairUp P calls (lean.filterMap fun (l, f) => (ns.lookup l).map (f, ·))).map (fun (f, n) => (f, joined (path ++ [n]))) |>.filter (have_.contains ·.2)
    let theirs := subs.flatMap fun us => (us.head?.map (·.2.fns)).getD []
    (path, { own := have_, fns := mine ++ theirs.filter (fun (f, _) => (mine.lookup f).isNone), used }) :: subs.flatten

/-! ## The program that it is compared with -/

/-- The strings in a term. -/
partial def strings : Expr → StateM (Std.HashSet String) Unit
  | .app f a => do strings f; strings a
  | .lit (.strVal s) => modify (·.insert s)
  | _ => pure ()
/-- What `W` says of the names of the program, as tables. -/
def spelling (w : Check.World) (js : JProg) : Tree.Spelling :=
  let used : Std.HashSet String := Id.run do
    let mut out : Std.HashSet String := ({} : Std.HashSet String).insert "value"
    for (_, f) in js do
      for x in f.params ++ bound f.body do out := out.insert x
    for (_, d) in w.types do for (k, fs) in d.ctors do
      out := out.insert k
      for (f, _) in fs do out := out.insert f
    return out
  let names := used.toList.mergeSort (· ≤ ·)
  let table (h : String → String) := names.filterMap fun x => if h x == x then none else some (x, h x)
  ⟨table safe, table w.field, table w.variant⟩
where
  bound : List JS → List String
    | [] => []
    | s :: ss => (match s with
      | .const x .. | .decl x _ | .set x _ => [x]
      | .block b => bound b
      | .ifS _ a b => bound a ++ bound b
      | .switch _ cs d => cases cs ++ bound d
      | _ => []) ++ bound ss
  cases : List (String × List JS) → List String | [] => [] | (_, b) :: cs => bound b ++ cases cs

/-- What a file was found to be, against the program that it is the code of. -/
structure Found where
  own : List Read.Fn
  /-- what the names in the file are, those of what it imports by their paths -/
  world : Check.World
  /-- the file, and those that it imports -/
  units : List Tree.Unit'
  spelling : Tree.Spelling
  /-- the twins, by the functions that call them: the function, its twin, and the twin's types -/
  calls : List (String × String × List Ty × Ty)
  /-- what isn't written as the proofs say -/
  not : List String

/-- `pub`: the names under which the exported functions are called. -/
def readFile (text : String) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) (deps : List Dep := []) : Found :=
  let P : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let deps' := (deps.flatMap Dep.all).foldl (fun ds d => if ds.any (·.path == d.path) then ds else ds ++ [d]) []
  let files := deps'.map (·.path)
  let (own, unread) := linked files [] text
  let theirs := deps'.map fun | .mk path t .. => (path, (linked files path t).1, typesIn t)
  let mine := own.map (·.name)
  let units := deps.flatMap (·.units P st.plain.toList fun p => ((theirs.lookup p).map fun (fs, _) => fs.map (·.name)).getD [])
  let direct := deps.flatMap fun d => ((units.lookup d.path).map (·.fns)).getD []
  let here := w.fns.filter fun (_, n) => mine.contains n
  let fns := here ++ direct.filter fun (f, _) => (here.lookup f).isNone
  let units := { own := mine, fns, used := keywords ++ w.fns.map (·.2) } :: (units.foldl (fun us u => if us.any (·.1 == u.1) then us else us ++ [u]) []).map (·.2)
  -- a type that another file has goes by its path
  let types := typesIn text
  let types := w.types.map fun (l, d) => if types.contains d.base then (l, d) else match theirs.find? (·.2.2.contains d.base) with
    | some (p, _) => (l, { d with base := joined (p ++ [d.base]) }) | none => (l, d)
  let w := { w with types, fns }
  let sp := spelling w js
  let all := own ++ theirs.flatMap (·.2.1)
  let calls := st.twins.filterMap fun (f, t) => match pub.lookup f, w.fns.lookup t, w.sigs.lookup t with
    | some p, some n, some (ts, r) => if Tree.isWrapper all ts r p n then some (p, n, ts, r) else none
    | _, _, _ => none
  let known := w.fns.map (·.2) ++ calls.map (·.1)
  let twice (xs : List String) := xs.zipIdx.filterMap fun (x, i) => if (xs.take i).contains x then some s!"{x}, again" else none
  let ps := parts text
  let types := ps.filterMap fun | .type n => some n | _ => none
  { own := all, world := w, units, spelling := sp, calls
    not := unread ++ ((st.fns.toList.filter fun f => !Tree.fnWritten cfg (sp.unit w.types w.sigs) units all (f.name, f.params, f.code)).map (·.name)) ++
      -- a function that the file has no name for, though one of it calls it: of an exported one alone it is asked here
      ((pub.filter fun (f, _) => (w.fns.lookup f).isNone).map (·.1)) ++
      ((pub.filter fun (f, p) => w.fns.lookup f != some p && !calls.any (·.1 == p)).map fun (_, p) => s!"{p}, as the host calls it") ++
      -- a function that is none of the program's
      ((own.map (·.name)).filter (!known.contains ·)) ++
      -- two of one name, a type that has the name of one of Rust's, and code that is in no function
      twice (own.map (·.name)) ++ twice types ++ types.filter (reservedTypes.contains ·) ++
      ps.filterMap (fun | .stray l => some l | .import_ l => if isRuntime l then none else some l | _ => none) ++
      twice (ps.filterMap fun | .import_ l => some l | _ => none) ++
      (if (sp.w w.types w.fns w.sigs).ok then [] else ["the types"]) }

/-- What the printer was given. -/
def worldOf (st : St) (roots : List Name) : MetaM (Option Check.World) := do
  let seen ← IO.mkRef (none : Option Check.World)
  discard <| moduleText st roots fun w _ _ _ => seen.set (some w)
  seen.get
/-- The types of what `text_ok` asks of a file, and of none of its functions: `hB`, `hM`, `hN`. -/
def sharedFacts (C cx U W F : Expr) : MetaM (List Expr) := do
  let lem ← mkConstWithFreshMVarLevels ``Tree.text_ok
  let (xs, _, _) ← forallMetaTelescope (← inferType lem)
  for (n, v) in [(`C, C), (`cx, cx), (`files, U), (`W, W), (`fns, F)] do
    for x in xs do if (← x.mvarId!.getDecl).userName == n then x.mvarId!.assign v
  [`hB, `hM, `hN].mapM fun n => do
    for x in xs do if (← x.mvarId!.getDecl).userName == n then return ← instantiateMVars (← inferType x)
    throwError "text_ok has no {n}"
/-- Proves the theorems of the roots, about the file's functions: their names, and what of the file is not as the proofs say. -/
def proveText (text : String) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (pub : List (String × String)) (key : Name := .anonymous) (deps : List Dep := []) : MetaM (List Name × List String) := do
  let t0 ← IO.monoMsNow
  let kb := base ++ key
  let some js := toJS cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Rust"
  let some w ← worldOf st pubRoots | return ([], ["no functions"])
  let found := readFile text cfg st w js pub deps
  let w := found.world
  smallLog s!"rust: read and compared in {(← IO.monoMsNow) - t0} ms"
  unless found.not.isEmpty do return ([], found.not)
  TypeScript.declareCfg cfg kb
  let P := mkConst (base ++ `prog); let C := mkConst (kb ++ `cfg)
  let tt := mkConst ``Bool.true
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) tt
  let isTrue (b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b tt
  let rb := kb ++ `rust
  let decl (n : Name) (type value : Expr) := addDecl <| .defnDecl { name := rb ++ n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  let sp := toExpr found.spelling
  let more := #[toExpr w.types, toExpr w.fns, toExpr w.sigs]
  let W := mkConst (rb ++ `world); let cx := mkConst (rb ++ `known); let U := mkConst (rb ++ `files); let F := mkConst (rb ++ `functions)
  let some (.defnInfo pv) := (← getEnv).find? (base ++ `prog) | throwError "no {base ++ `prog}"
  let mut tails := #[pv.value]
  while tails.back!.isAppOfArity ``List.cons 3 do tails := tails.push tails.back!.appArg!
  let hW ← withOptions (Elab.async.set · false) do
    decl `world (mkConst ``Tree.W) (mkAppN (mkConst ``Tree.Spelling.w) (#[sp] ++ more))
    decl `known (mkForall `u .default (mkConst ``Tree.Unit') (mkConst ``Tree.Cx)) (mkAppN (mkConst ``Tree.Spelling.unit) #[sp, toExpr w.types, toExpr w.sigs])
    decl `files (toTypeExpr (List Tree.Unit')) (toExpr found.units)
    decl `functions (toTypeExpr (List Read.Fn)) (toExpr found.own)
    Kernel.addThm { name := rb ++ `world_ok, levelParams := [], type := isTrue (mkApp (mkConst ``Tree.W.ok) W), value := refl }
    let args := #[C, cx, U, F]
    let n := tails.size - 1
    -- (what the names are is worked out again in each, and the kernel keeps what it worked out until the end of one: fewer take less
    -- time and more memory)
    let chunk := 40
    let mut pf := mkAppN (mkConst ``Tree.written_nil) args
    for i in ((List.range ((n + chunk - 1) / chunk)).map (· * chunk)).reverse do
      let k := min chunk (n - i)
      let name := rb ++ (`written).appendIndexAfter i
      Kernel.addThm { name, levelParams := [], type := isTrue (mkAppN (mkConst ``Tree.writtenUpTo) (args ++ #[toExpr k, tails[i]!])), value := refl }
      pf := mkAppN (mkConst ``Tree.written_upTo) (args ++ #[toExpr k, tails[i]!, mkConst name, pf])
    let .forallE _ _ (.forallE _ tH tJ _) _ ← inferType (mkAppN (mkConst ``Tree.written_isSome) (args ++ #[P])) | throwError "written_isSome: unexpected type"
    Kernel.addThm { name := rb ++ `file_written, levelParams := [], type := tH, value := pf }
    unless (← getEnv).contains (kb ++ `hasJS) do
      let lem := mkAppN (mkConst ``Tree.written_isSome) (args ++ #[P])
      let .forallE _ tD _ _ ← inferType lem | throwError "written_isSome: unexpected type"
      Kernel.addThm { name := kb ++ `shapes, levelParams := [], type := tD, value := refl }
      Kernel.addThm { name := kb ++ `hasJS, levelParams := [], type := tJ, value := mkApp2 lem (mkConst (kb ++ `shapes)) (mkConst (rb ++ `file_written)) }
    return mkConst (rb ++ `file_written)
  smallLog s!"rust: the kernel compared the file ({w.fns.length} functions) in {(← IO.monoMsNow) - t0} ms"
  let D := mkConst (kb ++ `types)
  let hW' := mkConst (rb ++ `world_ok)
  -- (the file is the first)
  let tFns := toTypeExpr (List (String × String))
  -- what every root's theorem uses, once
  let hB := mkConst (rb ++ `units_ok); let hM := mkConst (rb ++ `first); let hN := mkConst (rb ++ `noSome)
  let shared ← sharedFacts C cx U W F
  for ((n, v), type) in [(`units_ok, mkAppN (mkConst ``Tree.Spelling.units) (#[sp] ++ more ++ #[hW'])),
      (`first, mkApp3 (mkConst ``List.Mem.head [0]) tFns (toExpr w.fns) (toExpr (found.units.drop 1 |>.map (·.fns)))),
      (`noSome, mkApp2 (mkConst ``Eq.refl [1]) (toTypeExpr (Option Read.Fn)) (mkApp (mkConst ``Option.none [0]) (mkConst ``Read.Fn)))].zip shared do
    Kernel.addThm { name := rb ++ n, levelParams := [], type, value := v }
  -- the wrappers, all in one: what the names are is worked out once
  let calls := toExpr found.calls
  Kernel.addThm { name := rb ++ `wrappers_ok, levelParams := [], type := isTrue (mkApp2 (mkConst ``Tree.areWrappers) F calls), value := refl }
  let mut wraps := #[]
  let mut rest := calls
  let mut pf := mkConst (rb ++ `wrappers_ok)
  for (p, n, ts, r) in found.calls do
    let tl := rest.appArg!
    wraps := wraps.push (n, p, ts, r, mkAppN (mkConst ``Tree.areWrappers.head) #[F, mkStrLit p, mkStrLit n, toExpr ts, toExpr r, tl, pf])
    pf := mkAppN (mkConst ``Tree.areWrappers.tail) #[F, rest.appFn!.appArg!, tl, pf]
    rest := tl
  let wrappers := wraps
  let thms ← TypeScript.proveRoots "rust.file" (· ++ `rust ++ `file) base st roots
    { ty := mkForall `k .default (mkConst ``Nat) (mkForall `vs .default (mkApp (mkConst ``List [0]) (mkConst ``Model.Val)) (mkApp (mkConst ``Option [0]) (mkConst ``Model.Val)))
      fits := fun o t h => mkAppN (mkConst ``Tree.HostFns) #[held t, o, D, W, h]
      none := (noHost, mkAppN (mkConst ``Tree.HostFns.none) #[held TypeScript.noTypes, D, W, noHost]) }
    fun x => do
      let some n := w.fns.lookup x.f.name | return none
      let hg := mkAppN (mkConst ``Tree.lookup_of_look) #[mkConst ``String, toExpr w.fns, mkStrLit x.f.name, mkStrLit n, mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) (mkConst ``String)) (toExpr (some n))]
      let pf := mkAppN (mkConst ``Tree.text_ok) #[held x.types, x.o, C, P, cx, U, W, F, x.host, mkConst ((Name.num (kb ++ `types) 0).str "ok"), x.fits, mkConst (kb ++ `hasJS), hW', hB, hM, hN, hW,
        mkStrLit x.f.name, mkStrLit n, toExpr x.f.params, qE x.f.code, toExpr x.f.sig.1, toExpr x.f.sig.2, x.vs, x.v, x.hf, x.hS, hg, x.hS, x.hv]
      -- of a twin it is said under the name that the host calls
      let some (_, p, ts, r, hw) := wrappers.find? (·.1 == n) | return some pf
      return some <| mkAppN (mkConst ``Tree.wrapped_ok) #[held x.types, W, D, F, x.host, toExpr ts, toExpr r, x.vs, x.v, mkStrLit p, mkStrLit n, hw, pf]
  return (thms, [])
where
  held (types : Expr) : Expr := mkApp2 (mkConst ``JHost.mk) types (mkLambda `k .default (mkConst ``Nat) (mkLambda `τ .default (mkConst ``Ty)
    (mkLambda `ws .default (mkApp (mkConst ``List [0]) (mkConst ``J)) (mkApp (mkConst ``Option.none [0]) (mkConst ``J)))))
  noHost := mkLambda `k .default (mkConst ``Nat) (mkLambda `vs .default (mkApp (mkConst ``List [0]) (mkConst ``Model.Val)) (mkApp (mkConst ``Option.none [0]) (mkConst ``Model.Val)))

end Leanto.Backend.Rust
