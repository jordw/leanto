import Lean

/-!
# The `@[leanto]` attribute

`@[leanto]` marks a type or definition as part of the generated API: it is
generated, and host code can use it. Everything leanto generates starts from
the set of declarations carrying this tag; what they use is generated too, as
private code (docs/guide.md, "What to tag").

`@[leanto private]` checks a declaration the same way and generates it when
something reaches it, but keeps it private. A Lean `private def` is private
either way.

The attribute is applied after elaboration/compilation (so equation lemmas and
kernel definitions exist) and then runs `checkHook`, which `Leanto.Check`
sets to leanto's lowering: unsupported constructs are reported while Lean
elaborates the file (docs/design.md §1). A module that imports only
`Leanto.Attr` (the corpus does) gets the tag without the check.
-/

/-- `@[leanto]` or `@[leanto private]`. -/
syntax (name := leanto) "leanto" (ppSpace &"private")? : attr

namespace Leanto

open Lean

/-- Run on each declaration as `@[leanto]` is applied to it (set by `Leanto.Check`). -/
initialize checkHook : IO.Ref (Name → AttrM Unit) ← IO.mkRef fun _ => pure ()

/-- The tag; its parameter is whether the declaration is private
(`@[leanto private]`). -/
initialize leantoAttr : ParametricAttribute Bool ←
  registerParametricAttribute {
    name := `leanto
    descr := "generate this declaration with leanto (`@[leanto private]`: generated only when used, and private)"
    applicationTime := .afterCompilation
    getParam := fun n stx => do
      (← checkHook.get) n
      return !stx[1].isNone
  }

/-- Whether `n` carries `@[leanto]` or `@[leanto private]`. -/
def isTagged (env : Environment) (n : Name) : Bool :=
  (leantoAttr.getParam? env n).isSome

/-- Whether `n` is part of the generated API: tagged `@[leanto]`, not
`@[leanto private]`, and not a Lean `private` declaration. -/
def isPublic (env : Environment) (n : Name) : Bool :=
  leantoAttr.getParam? env n == some false && !isPrivateName n

/-- All declarations tagged `@[leanto]` (public or private) in `env`, sorted by name. -/
def exportedDecls (env : Environment) : Array Name :=
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if isTagged env n then acc.push n else acc
  names.qsort Name.lt

end Leanto
