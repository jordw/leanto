import Lean
import Leanto.Attr
import Leanto.Lower
import Leanto.MetaLower

/-!
# Elaboration-time checks for `@[leanto]`

When `@[leanto]` is applied to a declaration, run leanto's lowering on it and
on the functions it reaches, and report each `LowerError` at the attribute,
with the message `leanto gen` prints. Options:

* `set_option leanto.check false`: no check (the tag is still added).
* `set_option leanto.check.warn true`: report warnings instead of errors.

Cost: each function is lowered once per file. Functions already checked
earlier in the file (a cache in the environment) and `@[leanto]`
declarations of imported modules (checked when those were built) are
skipped; library functions a module reaches are lowered once in that module.
-/

namespace Leanto.Check

open Lean

register_option leanto.check : Bool := {
  defValue := true
  descr := "check each `@[leanto]` declaration (and what it reaches) with leanto's lowering while elaborating"
}

register_option leanto.check.warn : Bool := {
  defValue := false
  descr := "report `@[leanto]` check failures as warnings instead of errors"
}

register_option leanto.frontend : String := {
  defValue := "lcnf"
  descr := "frontend to use for @[leanto] checks: lcnf or meta"
}

/-- Functions lowered (successfully or not) by earlier checks in this file. -/
initialize checkedExt : EnvExtension NameSet ← registerEnvExtension (pure {})

/-- Functions lowered by the `meta` frontend earlier in this file. -/
initialize checkedMetaExt : EnvExtension NameSet ← registerEnvExtension (pure {})

/-- Check `n`; return the errors without logging them. -/
def errorsFor (n : Name) : CoreM (Array Lower.LowerError) := do
  let env ← getEnv
  if leanto.frontend.get (← getOptions) == "meta" then
    let cached := checkedMetaExt.getState env
    let skip (m : Name) := cached.contains m ||
      ((env.getModuleIdxFor? m).isSome && isTagged env m)
    let ((), s) ← withoutModifyingEnv <| Meta.MetaM.run' <| (MetaLower.lowerRoots #[n] (· == n)).run { skip }
    modifyEnv (checkedMetaExt.modifyState · fun c => c.append s.fnSeen)
    return s.errors.map fun e => { decl := e.decl, msg := e.msg, loc := e.loc, via := e.via }
  let cached := checkedExt.getState env
  -- `@[leanto]` decls of imported modules were checked when they were built
  let skip (m : Name) := cached.contains m ||
    ((env.getModuleIdxFor? m).isSome && isTagged env m)
  -- lowering edits the environment (`Lcnf.getDecl?` switches off `@[csimp]`
  -- entries; the LCNF passes cache): keep none of it, or the compilation of
  -- later declarations in the file would change
  let ((), s) ← withoutModifyingEnv <| (Lower.lowerRoots #[n] (· == n)).run { skip }
  modifyEnv (checkedExt.modifyState · fun c => c.append s.fnSeen)
  return s.errors

def check (n : Name) : AttrM Unit := do
  let opts ← getOptions
  unless leanto.check.get opts do return
  let severity := if leanto.check.warn.get opts then MessageSeverity.warning else .error
  for e in ← errorsFor n do
    -- reported at `n`: say how `n` reaches the failing declaration
    let e := if e.decl == n || e.via.getLast? == some n then e else { e with via := e.via ++ [n] }
    logAt (← getRef) e.body severity

initialize checkHook.set check

end Leanto.Check
