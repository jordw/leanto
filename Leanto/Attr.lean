import Lean

/-!
# The `@[leanto]` attribute

Marks a type or definition for export. Everything leanto generates starts
from the set of declarations carrying this tag.
-/

namespace Leanto

open Lean

initialize leantoAttr : TagAttribute ←
  registerTagAttribute `leanto "mark a declaration for export to TypeScript, Ruby and Python"

/-- All declarations tagged `@[leanto]` in `env`, sorted by name. -/
def exportedDecls (env : Environment) : Array Name :=
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if leantoAttr.hasTag env n then acc.push n else acc
  names.qsort Name.lt

end Leanto
