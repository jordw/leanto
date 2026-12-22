import Leanto.Backend.Rust.RustHost
import Leanto.Backend.Rust.RustPrint
import Leanto.Backend.Rust.RustQuote
/-!
# The theorem of each exported function, from Lean to the Rust file

`proveText` reads the text of a generated file and has the kernel compare its functions with those that the proofs are about
(RustFile.lean). The theorem `f.rust.file` is then about the functions that the text reads as, with rt.rs's as the model has them.
-/
namespace Leanto.Backend.Rust
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data)

/-! ## What the text of a file is made of -/

deriving instance ToExpr for Shape
deriving instance ToExpr for Leanto.Backend.Go.Kind
deriving instance ToExpr for Data
deriving instance ToExpr for Tree.Spelling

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
  world : Check.World
  spelling : Tree.Spelling
  /-- the twins, by the functions that call them: the function, its twin, and the twin's types -/
  calls : List (String × String × List Ty × Ty)
  /-- what isn't written as the proofs say -/
  not : List String
def Found.cx (f : Found) : Tree.Cx := f.spelling.cx f.world.types f.world.fns f.world.sigs keywords

/-- `pub`: the names under which the exported functions are called. -/
def readFile (text : String) (cfg : ToJS.Cfg) (st : St) (w : Check.World) (js : JProg) (pub : List (String × String)) : Found :=
  let (own, unread) := readFunctions text
  let sp := spelling w js
  let c := sp.cx w.types w.fns w.sigs keywords
  let calls := st.twins.filterMap fun (f, t) => match pub.lookup f, w.fns.lookup t, w.sigs.lookup t with
    | some p, some n, some (ts, r) => if Tree.isWrapper own ts r p n then some (p, n, ts, r) else none
    | _, _, _ => none
  let known := w.fns.map (·.2) ++ calls.map (·.1)
  let twice (xs : List String) := xs.zipIdx.filterMap fun (x, i) => if (xs.take i).contains x then some s!"{x}, again" else none
  let ps := parts text
  let types := ps.filterMap fun | .type n => some n | _ => none
  { own, world := w, spelling := sp, calls
    not := unread ++ ((st.fns.toList.filter fun f => !Tree.fnWritten cfg c own (f.name, f.params, f.code)).map (·.name)) ++
      ((pub.filter fun (f, p) => w.fns.lookup f != some p && !calls.any (·.1 == p)).map fun (_, p) => s!"{p}, as the host calls it") ++
      -- a function that is none of the program's
      ((own.map (·.name)).filter (!known.contains ·)) ++
      -- two of one name, a type that has the name of one of Rust's, and code that is in no function
      twice (own.map (·.name)) ++ twice types ++ types.filter (("Rt" :: reservedTypes).contains ·) ++
      ps.filterMap (fun | .stray l => some l | .import_ l => if isRuntime l then none else some l | _ => none) ++
      twice (ps.filterMap fun | .import_ l => some l | _ => none) ++
      (if (sp.w w.types w.fns w.sigs).ok then [] else ["the types"]) }

/-- Proves the theorems of the roots, about the file's functions: their names, and what of the file is not as the proofs say. -/
def proveText (text : String) (cfg : ToJS.Cfg) (base : Name) (st : St) (roots pubRoots : List Name) (pub : List (String × String)) (key : Name := .anonymous) : MetaM (List Name × List String) := do
  let t0 ← IO.monoMsNow
  let kb := base ++ key
  let some js := toJS cfg (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Rust"
  -- what the printer was given
  let seen ← IO.mkRef (none : Option Check.World)
  discard <| moduleText st pubRoots fun w _ _ _ => seen.set (some w)
  let some w ← seen.get | return ([], ["no functions"])
  let found := readFile text cfg st w js pub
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
  let W := mkConst (rb ++ `world); let cx := mkConst (rb ++ `names); let F := mkConst (rb ++ `functions)
  let some (.defnInfo pv) := (← getEnv).find? (base ++ `prog) | throwError "no {base ++ `prog}"
  let mut tails := #[pv.value]
  while tails.back!.isAppOfArity ``List.cons 3 do tails := tails.push tails.back!.appArg!
  let hW ← withOptions (Elab.async.set · false) do
    decl `world (mkConst ``Tree.W) (mkAppN (mkConst ``Tree.Spelling.w) (#[sp] ++ more))
    decl `names (mkConst ``Tree.Cx) (mkAppN (mkConst ``Tree.Spelling.cx) (#[sp] ++ more ++ #[toExpr keywords]))
    decl `functions (toTypeExpr (List Read.Fn)) (toExpr found.own)
    Kernel.addThm { name := rb ++ `world_ok, levelParams := [], type := isTrue (mkApp (mkConst ``Tree.W.ok) W), value := refl }
    let args := #[C, cx, F]
    let n := tails.size - 1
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
  smallLog s!"rust: the file is what was proved ({w.fns.length} functions) in {(← IO.monoMsNow) - t0} ms"
  let D := mkConst (kb ++ `types)
  let hB := mkAppN (mkConst ``Tree.Spelling.base) (#[sp] ++ more ++ #[toExpr keywords, mkConst (rb ++ `world_ok)])
  let hN := mkApp2 (mkConst ``Eq.refl [1]) (toTypeExpr (Option Read.Fn)) (mkApp (mkConst ``Option.none [0]) (mkConst ``Read.Fn))
  let thms ← TypeScript.proveRoots "rust.file" (· ++ `rust ++ `file) base st roots
    { ty := mkForall `k .default (mkConst ``Nat) (mkForall `vs .default (mkApp (mkConst ``List [0]) (mkConst ``Model.Val)) (mkApp (mkConst ``Option [0]) (mkConst ``Model.Val)))
      fits := fun o t h => mkAppN (mkConst ``Tree.HostFns) #[held t, o, D, W, h]
      none := (noHost, mkAppN (mkConst ``Tree.HostFns.none) #[held TypeScript.noTypes, D, W, noHost]) }
    fun x => do
      let some n := w.fns.lookup x.f.name | return none
      let hg := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) (mkConst ``String)) (toExpr (some n))
      let pf := mkAppN (mkConst ``Tree.text_ok) #[held x.types, x.o, C, P, cx, W, F, x.host, mkConst ((Name.num (kb ++ `types) 0).str "ok"), x.fits, mkConst (kb ++ `hasJS), hB, hN, hW,
        mkStrLit x.f.name, mkStrLit n, toExpr x.f.params, qE x.f.code, toExpr x.f.sig.1, toExpr x.f.sig.2, x.vs, x.v, x.hf, x.hS, hg, x.hS, x.hv]
      -- of a twin it is said under the name that the host calls
      let some (p, _, ts, r) := found.calls.find? (·.2.1 == n) | return some pf
      return some <| mkAppN (mkConst ``Tree.wrapped_ok) #[held x.types, W, D, F, x.host, toExpr ts, toExpr r, x.vs, x.v, mkStrLit p, mkStrLit n, refl, pf]
  return (thms, [])
where
  held (types : Expr) : Expr := mkApp2 (mkConst ``JHost.mk) types (mkLambda `k .default (mkConst ``Nat) (mkLambda `τ .default (mkConst ``Ty)
    (mkLambda `ws .default (mkApp (mkConst ``List [0]) (mkConst ``J)) (mkApp (mkConst ``Option.none [0]) (mkConst ``J)))))
  noHost := mkLambda `k .default (mkConst ``Nat) (mkLambda `vs .default (mkApp (mkConst ``List [0]) (mkConst ``Model.Val)) (mkApp (mkConst ``Option.none [0]) (mkConst ``Model.Val)))

end Leanto.Backend.Rust
