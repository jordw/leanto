import Leanto.Cli.Gen.Page
import Leanto.Frontend.HostTwin

/-! The stages of `leanto gen` in their order (`build`), for a module and for the models that it uses (`buildDep`). -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-- What is kept of a gen's proofs, for a certificate or other checkers: the theorems about each language's file, and all of the proofs. -/
structure Kept where
  theorems : List (String × List Name) := []
  env : Option Environment := none

/-- What a build gives: for each target its files, and with `Depth.all` what was proved of them. -/
structure Built where
  outputs : List Output := []
  /-- By the target's code, if they were asked for. -/
  names : List (String × FileNames) := []
  kept : Kept := {}
  /-- The file with Lean's `Except`, if one of the languages needs it. -/
  common : Option DepBuild := none
  /-- What to say of exported functions that another has the name of. -/
  renamed : List String := []
  /-- What to say of the recursion that is no loop, in the first language. -/
  recursion : List String := []

/-- Where a build is, for who says why it failed. -/
structure Stage where
  target : Target
  /-- Past what comes before any language. -/
  inLanguage : Bool

/-- The exported functions that can't have their name, since another exported one of the same model, in another namespace, has it. -/
def renamed (env : Environment) (st : St) (roots : List Name) : List String :=
  let named := roots.filterMap fun r => (st.plain.find? r).map fun n => (r, n)
  named.filterMap fun (r, n) =>
    let wanted := Frontend.own env (fun t => match t.toList with | c :: cs => String.ofList (c.toLower :: cs) | [] => t) r
    (named.find? fun (q, m) => q != r && m == wanted).map fun (q, _) => s!"`{r}` is `{n}` in the generated code, as `{q}` is `{wanted}` there: rename one of them, if a host could take one for the other"

/-- Translates the module's functions together, prints them for each target, and proves as much as `depth` says. The translation and its
proof depend only on whether the language has `forms`: targets that agree share them, and targets with one `cfgKey` share the kernel's
check that the program translates. `contract`: by language, what the functions' comments say of their specs. `stage` is kept up to date. `calls`:
as for `pageOf`. -/
def build (ts : List Target) (o : Opts) (x : Exports) (depth : Depth) (contract : String → List (Name × List String) := fun _ => [])
    (withNames := false) (stage : Option (IO.Ref (Option Stage)) := none) (calls := false) : MetaM Built := do
  let at_ (s : Stage) : MetaM Unit := do if let some r := stage then r.set (some s)
  let mut cores : List Core := []
  let mut out : Built := {}
  let env ← getEnv
  for t in ts, i in [0:ts.length] do
    at_ { target := t, inLanguage := false }
    let core ← match cores.find? fun c => c.forms == t.forms && if c.words.isEmpty then !t.words.any (c.st.used.contains ·.toName) else c.words == t.words with
      | some core => pure core
      | none => coreOf t.forms t.words o x depth
    at_ { target := t, inLanguage := true }
    cores := core :: cores
    if out.common.isNone && usesExcept t core then out := { out with common := some (← exceptFile ts o) }
    let page ← pageOf t i o x core (contract t.code) calls out.common
    if i == 0 then out := { out with recursion := Deep.summary page.recursion, renamed := renamed env core.st x.roots }
    if withNames then out := { out with names := (t.code, ← page.names) :: out.names }
    if depth == .all then out := { out with kept.theorems := out.kept.theorems ++ [(t.code, ← page.prove)] }
    out := { out with outputs := out.outputs ++ [(page.withCommon out.common).output] }
  if depth == .all then out := { out with kept.env := some (← getEnv) }
  return out

/-- The roots with a function-typed parameter (a callback). -/
def callbackRoots (env : Environment) (roots : List Name) : IO (List Name) := do
  let mut out := []
  for r in roots do
    match ← run1 env (do
      let t ← Lean.Meta.inferType (← Lean.Meta.mkConstWithFreshMVarLevels r)
      Lean.Meta.forallTelescope t fun xs _ => xs.anyM fun x => do
        let t ← Lean.Meta.whnf (← Lean.Meta.inferType x)
        return t.isForall && !(← Lean.Meta.isProp t)) with
    | .ok true => out := out ++ [r]
    | _ => pure ()
  return out

/-- `mod`'s own model's root functions (what its gen exports). -/
def rootsOf (env : Environment) (mod : Name) : IO (List Name) :=
  (Leanto.ownExportedDecls env mod).toList.filterM fun n => do
    let isType ← run1 env do forallTelescope (← inferType (← mkConstWithFreshMVarLevels n)) fun _ r => return r.isSort
    return !(isType matches .ok true)

/-- Generate a dependency model (recursively, with its own dependencies
transformed), for the comparison `gen` makes and the core names it exports. It isn't proved: its own gen did that, and what a
model uses of it is proved again as part of that model. -/
partial def buildDep (targets : List (Target × System.FilePath)) (o : Opts)
    (env : Environment) (dep : DepInfo) : ExceptT String IO DepBuild := do
  let roots ← rootsOf env dep.module
  let deps ← ExceptT.mk (run1 env (computeDeps dep.module roots))
  let subs ← deps.mapM (buildDep targets o env)
  let (env, twinOf, twinTypes) ← ExceptT.mk (Leanto.Frontend.HostTwin.make env dep.module roots run1 runCommands)
  let b ← ExceptT.mk <| run1 env <|
    build (targets.map (·.1)) { o with deps, cross := subs } { mod := dep.module, roots, twinOf, twinTypes } .print (withNames := true)
  return { module := dep.module, model := dep.model, results := b.outputs, names := b.names, subs := subs ++ b.common.toList }

end Leanto.Cli.Gen
