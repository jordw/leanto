import Leanto.Cli.Gen.Files
import Leanto.Schema.Schema
import Leanto.Backend.Idents

/-! A module that uses other models: which they are, and how its file is pointed at theirs. -/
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

/-- The (word, replacement) pairs that point this model's file at its
dependencies' core layers and types, for target index `idx`. `all`: also of
types that `mainText` doesn't mention, for the files beside it. -/
def replacesFor (t : Target) (o : Opts) (st : St) (idx : Nat) (mainText : String) (all := false) :
    List (String × String) := Id.run do
  let has (text word : String) : Bool := all || has text word
  let mut reps : List (String × String) := []
  -- what the type is written as in `mainText`
  let nameOf (c : Name) : String := (objStr (Leanto.Schema.typeNames [t.code] ((o.called.lookup c).getD c)) t.code).getD ""
  for dep in o.deps do
    let pfx := t.qualifier o dep
    let depBuild := o.cross.find? (·.module == dep.module)
    let built := depBuild.bind (·.results[idx]?)
    let depText := (built.bind (·.text)).getD ""
    let depPubs := (built.map (·.pub)).getD []
    for op in dep.ops do
      let plain := (st.plain.toList.find? (·.1 == op)).map (·.2)
      let pub := (depPubs.find? (·.fn == op.toString)).map (·.name)
      match plain, pub with
      | some pl, some pb =>
        -- (as its own gen named it; `f` and `fCore` can both be functions of the user's)
        let core := ((depBuild.bind fun b => (b.namesIn t.code).fns.lookup op)).getD (t.coreName pb depText)
        match (t.callNames pl).find? (fun cand => Gen.has mainText (cand ++ "(")) with
        | some cand => reps := reps ++ [(cand, pfx ++ core)]
        | none => pure ()
      | _, _ => pure ()
    for ty in dep.types do
      match objStr (Leanto.Schema.typeNames [t.code] ty) t.code with
      | some host =>
        let here := nameOf ty
        if has mainText here then reps := reps ++ [(here, pfx ++ host)]
        if has mainText (t.coreType here) then reps := reps ++ [(t.coreType here, pfx ++ t.coreType host)]
      | none => pure ()
    if t.variantsNamed then
      for ty in dep.types do
        match st.types.find? (·.lean.isAppOf ty) with
        | some ti =>
          let shapeEnum := ti.ctors.all (fun c => c.2.isEmpty)
          -- (where an enumeration's values are strings, they are no names: a field can be called as one)
          for (cn, _) in if shapeEnum && !t.enumsNamed then [] else ti.ctors do
            match objStr (Leanto.Schema.variantNames [t.code] ty shapeEnum cn) t.code with
            | some v =>
              let host := (objStr (Leanto.Schema.typeNames [t.code] ty) t.code).getD ""
              let v' := (objStr (Leanto.Schema.variantNames [t.code] ((o.called.lookup ty).getD ty) shapeEnum cn) t.code).getD v
              if has mainText v' then reps := reps ++ [(v', pfx ++ v)]
              -- (a type with a twin has its constructors twice: `RuleNot` and `RuleCoreNot`)
              if !host.isEmpty && v.startsWith host then
                let k := (v.drop host.length).toString
                let here := t.coreType (nameOf ty) ++ k
                if has mainText here then reps := reps ++ [(here, pfx ++ t.coreType host ++ k)]
            | none => pure ()
        | none => pure ()
  return reps

/-- The models that the dependencies' files import in turn, and that aren't dependencies themselves. -/
def below (o : Opts) : List DepBuild := (closure o.cross).filter fun b => !o.deps.any (·.module == b.module)
/-- What every model takes from one file: Lean's `Except`, which is no model's (`Target.oneExcept`). -/
def ofAll : DepInfo := ⟨`Leanto, `Leanto.Result, [], [``Except]⟩

/-- The model that has the type `c`. -/
def homeOf (env : Environment) (c : Name) : Option Name := if ofAll.types.contains c then some ofAll.model else Leanto.declModel env c

/-- The program's types that `model` has, those that only a function's body mentions too. -/
def typesOf (env : Environment) (st : St) (model : Name) : List Name :=
  (st.types.toList.filterMap (·.lean.getAppFn.constName?)).eraseDups.filter fun c => homeOf env c == some model

/-- The end of a name of `namesApart`. -/
def apartMark (m : Name) : String :=
  let n := toString ((hash m.toString).toNat % 10 ^ 12)
  "Q" ++ String.ofList (List.replicate (12 - n.length) '0') ++ n ++ "Z"
/-- Other names for the types of other models that are called as another type of the program is, or as one of its functions, in the language `t`, a type and its twin
together: the printers write those, and what points the file at the others' puts their own in. They end in a number and a letter that no
name of a user's has, so that what is left of them can be told from any other text (`printed`). -/
def namesApart (t : Target) (env : Environment) (st : St) (twins : List (Name × Name)) : List (Name × Name) :=
  let first (c : Name) : Name := ((twins.find? (·.2 == c)).map (·.1)).getD c
  let cs := (st.types.toList.filterMap (·.lean.getAppFn.constName?)).eraseDups
  let fns := st.plain.toList.map fun (f, _) => t.publicName f.getString!
  cs.filterMap fun c => do
    let m ← if t.oneExcept then homeOf env (first c) else Leanto.declModel env (first c)
    unless st.omitTypes.contains c && (fns.contains (t.typeName c) || cs.any fun d => first d != first c && t.typeName d == t.typeName c) do none
    let part := String.join (m.components.map fun p => String.ofList (p.toString.toList.filter (·.isAlphanum)))
    some (c, .mkSimple (c.getString! ++ "Of" ++ part ++ apartMark m))

/-- Point a generated main file at its dependencies: rewrite calls to their
core functions and mentions of their (host and core) types to the imported
names. The dependency's own file carries those definitions. -/
def transformFiles (t : Target) (o : Opts) (st : St) (mod : Name) (idx : Nat) (types : Name → List Name)
    (files : List (String × String)) : List (String × String) :=
  let mainText := ((files.head?).map (·.2)).getD ""
  let reps := replacesFor t o st idx mainText
  -- (Ruby's signatures mention types that its code doesn't, and need no import for it; they call nothing: an enumeration is called there as a
  -- function can be)
  let env := o.deps ++ (below o).map fun b => ⟨b.model, b.module, [], types b.model⟩
  let beside := replacesFor t { o with deps := env.map fun d => { d with ops := [], types := (d.types ++ types d.model).eraseDups } } st idx mainText (all := true)
  files.zipIdx.map fun ((path, text), i) =>
    (path, if i == 0 then applyReplaces t.code text reps (t.ownPath o (mod.components.map toString)) else t.repoint o (mod.components.map toString) beside path text)

end Leanto.Cli.Gen
