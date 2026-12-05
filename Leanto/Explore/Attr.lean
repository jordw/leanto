import Lean
import Leanto.Explore.Spec

/-!
# `@[leanto_explore]`

Tags a model for `leanto explore`. The declaration is a
`Leanto.Explore.Spec S E`, or a function `(cfg : C) → Spec S E` from a
configuration structure `C` whose fields are all `Nat` with default values
(the bounds: each field is a command-line option).

The attribute checks that, then defines `<decl>.exploreEntry :
Leanto.Explore.ModelEntry`: the model with its types erased (`Spec.pack`, which
needs `BEq S` and `Hashable S`), the bounds' names, defaults and docstrings,
and the declaration's docstring. `leanto explore` imports the module and
evaluates these entries; `leanto_explore_models%` is the list of every entry
in the environment, for a compiled explorer of your own
(`def main := Leanto.Explore.Cli.main leanto_explore_models%`).
-/

namespace Leanto.Explore
open Lean Elab Meta Term

def entrySuffix : String := "exploreEntry"

/-- The entry `@[leanto_explore]` defines for `decl`. -/
def entryName (decl : Name) : Name := decl.str entrySuffix

/-- The bounds of a model taking a configuration structure: its fields,
each `Nat` with a default. -/
def configFields (C : Name) : MetaM (Array Name) := do
  let env ← getEnv
  unless isStructure env C do
    throwError "@[leanto_explore]: the model's parameter must be a configuration structure \
      (fields of type Nat with defaults), not {C}"
  let fields := getStructureFieldsFlattened env C (includeSubobjectFields := false)
  for f in fields do
    let some proj := getProjFnForField? env C f | throwError "@[leanto_explore]: {C}.{f} has no projection"
    let ty ← forallTelescopeReducing (← getConstInfo proj).type fun _ b => whnf b
    unless ty.isConstOf ``Nat do
      throwError "@[leanto_explore]: field {f} of {C} has type {ty}; every field of a model's \
        configuration must be a Nat (a bound, set with --{f} on the command line)"
    if (getDefaultFnForField? env C f).isNone then
      throwError "@[leanto_explore]: field {f} of {C} needs a default value (the bound used \
        when --{f} is not given)"
  return fields

def mkEntry (decl : Name) : TermElabM Expr := do
  let info ← getConstInfo decl
  let doc := ((← findDocString? (← getEnv) decl).getD "").trimAscii.toString
  let config ← forallTelescopeReducing info.type fun xs body => do
    unless body.getAppFn.isConstOf ``Spec do
      throwError "@[leanto_explore]: {decl} must be a Leanto.Explore.Spec S E, or a function from a \
        configuration structure to one; its type is {info.type}"
    let S := body.getArg! 0
    for cls in [``BEq, ``Hashable] do
      let ok ← try pure (← synthInstance? (← mkAppM cls #[S])).isSome catch _ => pure false
      unless ok do
        throwError "@[leanto_explore]: the state type {S} needs BEq and Hashable instances, to tell \
          states apart (add `deriving BEq, Hashable` to it)"
    match xs with
    | #[] => return none
    | #[x] =>
      let C ← whnf (← inferType x)
      let some C := C.constName? | throwError "@[leanto_explore]: {decl}'s parameter must be a structure"
      return some (C, ← configFields C)
    | _ => throwError "@[leanto_explore]: {decl} takes {xs.size} parameters; put the bounds in one \
        configuration structure"
  let get := mkIdent `get
  let declId := mkCIdent decl
  let (spec, params) ← match config with
    | none => pure (← `($declId), #[])
    | some (C, fields) =>
      let env ← getEnv
      let cId := mkCIdent C
      let dflt (f : Name) : TermElabM Term := `($(mkCIdent (C ++ f)) ({} : $cId))
      let args ← fields.mapM fun f => do `(Option.getD ($get $(quote f.toString)) $(← dflt f))
      let ctor := getStructureCtor env C
      let params ← fields.mapM fun f => do
        let d := ((← findDocString? env (C ++ f)).getD "").trimAscii.toString
        `(({ name := $(quote f.toString), default := $(← dflt f), doc := $(quote d) } : Leanto.Explore.Bound))
      pure (← `($declId ($(mkCIdent ctor.name) $args*)), params)
  let stx ← `(({ decl := $(quote decl.toString), description := $(quote doc), params := [$params,*],
                 build := fun ($get : String → Option Nat) =>
                   Leanto.Explore.Spec.pack $spec $(quote decl.getString!) $(quote doc) } : Leanto.Explore.ModelEntry))
  let e ← elabTermEnsuringType stx (Lean.mkConst ``ModelEntry)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "@[leanto_explore]: could not elaborate the entry for {decl}"
  return e

def addEntry (decl : Name) : AttrM Unit := do
  let value ← (mkEntry decl).run' |>.run'
  let name := entryName decl
  addAndCompile <| .defnDecl { name, levelParams := [], type := Lean.mkConst ``ModelEntry, value,
                                hints := .opaque, safety := .safe }

initialize exploreAttr : TagAttribute ←
  registerTagAttribute `leanto_explore
    "explore this model with `leanto explore` (a Leanto.Explore.Spec, or a function from a configuration structure to one)"
    (validate := addEntry) (applicationTime := .afterCompilation)

/-- Every declaration tagged `@[leanto_explore]` in `env`, imported ones
first (in module order), then the current module's, each in declaration
name order. -/
def exploreDecls (env : Environment) : Array Name := Id.run do
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    let ms := exploreAttr.ext.getModuleEntries env i
    out := out ++ ms.qsort Name.lt
  let cur := exploreAttr.ext.getState env |>.toArray.qsort Name.lt
  return out ++ cur.filter (!out.contains ·)

/-- `leanto_explore_models%`: the list of every `@[leanto_explore]` entry in
scope, as a `List Leanto.Explore.ModelEntry`. -/
syntax (name := exploreModels) "leanto_explore_models%" : term

@[term_elab exploreModels] def elabExploreModels : TermElab := fun _ _ => do
  let names := exploreDecls (← getEnv)
  let items := names.toList.map fun n => Lean.mkConst (entryName n)
  return items.foldr (fun e acc => mkApp3 (Lean.mkConst ``List.cons [0]) (Lean.mkConst ``ModelEntry) e acc)
    (mkApp (Lean.mkConst ``List.nil [0]) (Lean.mkConst ``ModelEntry))

end Leanto.Explore
