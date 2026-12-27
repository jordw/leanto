import Leanto.Cli.Gen.Build

/-! What `leanto gen` and `leanto lint` do alike: they look up what a module exports and uses, build it, and say which function is to blame. -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-- The inductive types `t` mentions, transitively through constructors'
field types (a public type with a private field exposes the private type). -/
partial def sigTypes (t : Expr) (seen : Array Name := #[]) : MetaM (Array Name) := do
  let mut out := seen
  for c in t.getUsedConstants do
    unless out.contains c do
      out := out.push c
      let some (.inductInfo iv) := (← getEnv).find? c | continue
      for cn in iv.ctors do
        let ct ← inferType (← mkConstWithFreshMVarLevels cn)
        out ← forallTelescope ct fun ys _ => do
          let mut acc := out
          for y in ys do acc ← sigTypes (← inferType y) acc
          return acc
  return out

/-- No private type in a public signature: each public root's parameters and
result (transitively) must not mention a `@[leanto private]` or Lean-private
type. The refusal names the function and the type. -/
def checkPublicSigs (env : Environment) (roots : List Name) : IO (Except String Unit) :=
  run1 env do
    for r in roots do
      unless Leanto.isPublic (← getEnv) r do continue
      let bad ← forallTelescope (← getConstInfo r).type fun xs res => do
        let mut tys : Array Name := #[]
        for x in xs do
          let t ← inferType x
          unless (← isProp t) || t.isSort do tys ← sigTypes t tys
        tys ← sigTypes res tys
        let env ← getEnv
        return tys.find? fun c =>
          (match env.find? c with | some (.inductInfo _) => true | _ => false) &&
            (Leanto.leantoAttr.getParam? env c == some true || isPrivateName c)
      match bad with
      | some c => throwError "{r}: its public signature mentions {c}, a private type (@[leanto private] or Lean-private): a public operation cannot expose a private type; make the type public or keep it out of the signature"
      | none => pure ()

/-- What gen works on: the module, loaded, and what of it is generated. -/
structure Job where
  targets : List (Target × System.FilePath)
  mod : Name
  /-- With the dependencies in it (`deps`, `cross`). -/
  o : Opts
  env : Environment
  roots : List Name

/-- The module's exported functions, and the models that it uses, generated for comparison. -/
def jobOf (env : Environment) (targets : List (Target × System.FilePath)) (mod : Name) (o : Opts) : Step Job := do
  -- only this model's own tagged declarations: gen of A does not export B's operations just because A imports B
  let roots ← rootsOf env mod
  if roots.isEmpty then refuse mod "no function has `@[leanto]`"
  orRefuse mod (checkPublicSigs env roots)
  let deps ← orRefuse mod (run1 env (computeDeps mod roots))
  let cross ← deps.mapM fun dep => orRefuse mod (at_ := s!"{dep.module}: ") (buildDep targets o env dep).run
  return { targets, mod, o := { o with deps, cross }, env, roots }

/-- The functions with their twins for hosts, and the environment that has these. -/
def Job.exports (j : Job) : Step (Environment × Exports) := do
  let whyNot ← IO.mkRef []
  let (env, twinOf, twinTypes) ← orRefuse j.mod (Leanto.Frontend.HostTwin.make j.env j.mod j.roots run1 runCommands (some whyNot))
  return (env, { mod := j.mod, roots := j.roots, twinOf, twinTypes, noTwin := ← whyNot.get })

/-- Says which of the functions can't be built (`again` builds some of them), or `e` if each can by itself. -/
def Job.blame (j : Job) (at_ : Stage) (depth : Depth) (e : String) (again : List Name → IO (Except String Built)) : IO Unit := do
  let mut bad := 0
  for r in j.roots do
    if let .error e ← again [r] then
      bad := bad + 1
      let at_ := match ← run1 j.env (place r) with | .ok p => p | .error _ => ""
      -- (what the translation says may begin with the function that it is about)
      let e := userError e
      IO.eprintln s!"{at_}error: {if e.startsWith s!"{r}: " then e else s!"{r}: {e}"}"
  let ok := s!"{j.roots.length - bad} of {j.roots.length} functions"
  let all := ", ".intercalate (j.targets.map (·.1.name))
  if bad == 0 then IO.eprintln s!"error: {j.mod}: {userError e}"
  else if depth != .all then IO.eprintln s!"leanto: {j.mod}: {ok} can be translated"
  else if at_.inLanguage || j.targets.length == 1 then IO.eprintln s!"leanto: {j.mod}: {ok} proved from Lean to {at_.target.name}; nothing written"
  else IO.eprintln s!"leanto: {j.mod}: {ok} can be translated, to any language; nothing written ({all})"

/-- `build` for the job's targets, or the exit code once it is said why not. -/
def Job.build (j : Job) (env : Environment) (x : Exports) (depth : Depth) (contract : String → List (Name × List String) := fun _ => []) : Step Built := do
  let ts := j.targets.map (·.1)
  let stage ← IO.mkRef none
  match ← run1 env (Gen.build ts j.o x depth contract (stage := some stage)) with
  | .ok b => return b
  | .error e =>
    match ← stage.get with
    | none => IO.eprintln s!"error: {j.mod}: {userError e}"
    | some at_ =>
      -- (the files of the models that it uses are by the languages' places: of this one alone, the first)
      let i := (ts.findIdx? (·.code == at_.target.code)).getD 0
      let o := { j.o with cross := j.o.cross.map (DepBuild.only i) }
      j.blame at_ depth e fun rs => run1 env (Gen.build [at_.target] o (x.only rs) depth contract)
    throw 1

end Leanto.Cli.Gen
