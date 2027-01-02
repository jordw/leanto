import Leanto.Cli.Gen.Files
import Leanto.Schema.Schema

/-! A module that uses other models: which they are, and what it takes from them. -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-- The dependencies of `mod` (for `roots`): other models whose public
operations the roots reach, or whose types their signatures mention. One per
model: a model's generated file is the gen of a module of it that declares
`@[leanto]` functions (its whole public API, whichever of them), so a type
declared in a sibling file with no functions (`Owner/Types.lean`) comes
through that file, never through its own. -/
def computeDeps (mod : Name) (roots : List Name) : MetaM (List DepInfo) := do
  let env ← getEnv
  let own := Leanto.targetModel mod
  let reached ← Leanto.Schema.reachConsts own roots
  let moduleOf (n : Name) : Name :=
    ((env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?).getD n
  -- a type is not an operation, tagged `@[leanto]` or not: it comes through
  -- its model's file, never makes a module of types that file
  let isType (n : Name) : Bool := match env.find? n with
    | some (.inductInfo _) => true
    | _ => false
  let mut ops : List (Name × Name) := []
  for c in reached do
    match Leanto.declModel env c with
    | some m => if m != own && Leanto.isPublic env c && !isType c then ops := (m, c) :: ops
    | none => pure ()
  let sigTypes (r : Name) : MetaM (Array Name) := do
    forallTelescope (← getConstInfo r).type fun xs res => do
      let mut acc : Array Name := #[]
      for x in xs do
        let t ← inferType x
        unless (← isProp t) || t.isSort do acc ← userTypes t acc
      return ← userTypes res acc
  let mut tys : List (Name × Name × Name) := []
  for r in roots do
    for ty in ← sigTypes r do
      match (Leanto.declModel env ty : Option Name) with
      | some mm => if mm != own then tys := (mm, ty, r) :: tys
      | none => pure ()
  let models := ((ops.map (·.1)) ++ (tys.map (·.1))).eraseDups
  let exported := Leanto.exportedDecls env
  let mut out : List DepInfo := []
  for m in models do
    let mine := exported.toList.filter fun n => Leanto.declModel env n == some m && !isType n
    let opMods := ((ops.filter (·.1 == m)).map fun x => moduleOf x.2).eraseDups
    let mods := (mine.map moduleOf).eraseDups
    let pick (l : List Name) : Option Name := (l.toArray.qsort Name.lt)[0]?
    let some depMod := (pick opMods).orElse fun _ => pick mods
      | let (_, ty, r) := (tys.find? (·.1 == m)).get!
        throwError "{r} mentions {ty}, of model {m} ({Leanto.modelWhy mod m}), but {m} exports no `@[leanto]` function, so it has no generated file to take {ty} from: export a function of {m} that mentions {ty}"
    -- every type taken from m must be in m's file: its exports' signatures reach it
    let mut carried : Array Name := #[]
    for n in mine do
      if ← isProp (← getConstInfo n).type then continue
      carried ← (do return carried ++ (← sigTypes n)) <|> pure carried
    for (mm, ty, r) in tys do
      if mm == m && !carried.contains ty then
        throwError "{r} mentions {ty}, of model {m} ({Leanto.modelWhy mod m}), but no `@[leanto]` function of {m} mentions it, so {m}'s generated file ({depMod}) does not carry it: export a function of {m} that mentions {ty}"
    let depOps := ((ops.filter (·.1 == m)).map (·.2)).eraseDups
    let depTys := ((tys.filter (·.1 == m)).map (·.2.1)).eraseDups
    let info : DepInfo := ⟨m, depMod, depOps, depTys⟩
    out := out ++ [info]
  return out

/-- A string field of a JSON object. -/
def objStr (j : Lean.Json) (k : String) : Option String :=
  match j.getObjVal? k with | .ok (.str s) => some s | _ => none

/-- What the type `c` and its constructors are called in its file. -/
def namesOfType (t : Target) (st : St) (c : Name) : List String :=
  let of (j : Lean.Json) : List String := (objStr j t.code).toList
  let host := of (Leanto.Schema.typeNames [t.code] c)
  host ++ host.map t.coreType ++ match st.types.find? (·.lean.isAppOf c) with
    | some ti => let enum := ti.ctors.all (·.2.isEmpty); ti.ctors.flatMap fun (k, _) => of (Leanto.Schema.variantNames [t.code] c enum k)
    | none => []

/-- The models that the dependencies' files import in turn, and that aren't dependencies themselves. -/
def below (o : Opts) : List DepBuild := (closure o.cross).filter fun b => !o.deps.any (·.module == b.module)
/-- What every model takes from one file: Lean's `Except`, which is no model's (`Target.oneExcept`). -/
def ofAll : DepInfo := ⟨`Leanto, `Leanto.Result, [], [``Except]⟩

/-- The model that has the type `c`. -/
def homeOf (env : Environment) (c : Name) : Option Name := if ofAll.types.contains c then some ofAll.model else Leanto.declModel env c

/-- The program's types that `model` has, those that only a function's body mentions too. -/
def typesOf (env : Environment) (st : St) (model : Name) : List Name :=
  (st.types.toList.filterMap (·.lean.getAppFn.constName?)).eraseDups.filter fun c => homeOf env c == some model

end Leanto.Cli.Gen
