import Lean

/-!
# The `@[leanto]` attribute

Marks a type or definition for export. Everything leanto generates starts
from the set of declarations carrying this tag.

The attribute is applied after compilation (so the compiler's stored LCNF of
the declaration exists) and then runs `checkHook`, which `Leanto.Check`
sets to leanto's lowering: unsupported constructs are reported while Lean
elaborates the file (docs/design.md §1). A module that imports only
`Leanto.Attr` (the corpus does) gets the tag without the check.
-/

namespace Leanto

open Lean

/-- Run on each declaration as `@[leanto]` is applied to it (set by `Leanto.Check`). -/
initialize checkHook : IO.Ref (Name → AttrM Unit) ← IO.mkRef fun _ => pure ()

initialize leantoAttr : TagAttribute ←
  registerTagAttribute `leanto "mark a declaration for export to TypeScript, Ruby and Python"
    (validate := fun n => do (← checkHook.get) n)
    (applicationTime := .afterCompilation)

/-- All declarations tagged `@[leanto]` in `env`, sorted by name. -/
def exportedDecls (env : Environment) : Array Name :=
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if leantoAttr.hasTag env n then acc.push n else acc
  names.qsort Name.lt

end Leanto
