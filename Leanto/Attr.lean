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
elaborates the file. A module that imports only
`Leanto.Attr` (the corpus does) gets the tag without the check.
-/

/-- `@[leanto]` or `@[leanto private]`. -/
syntax (name := leanto) "leanto" (ppSpace &"private")? : attr

/-- `@[leanto_cost_lint "<reason>"]`: opt a declaration out of the cost
lint), documenting why its apparently
superlinear shape is justified. The reason string is required by the
syntax, so the attribute cannot be applied bare. -/
syntax (name := leanto_cost_lint) "leanto_cost_lint" ppSpace str : attr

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

/-- The tag for `@[leanto_cost_lint "<reason>"]`; its parameter is the
reason string. -/
initialize costLintAttr : ParametricAttribute String ←
  registerParametricAttribute {
    name := `leanto_cost_lint
    descr := "opt a declaration out of the cost lint, with a reason (`@[leanto_cost_lint \"<reason>\"]`)"
    applicationTime := .afterCompilation
    getParam := fun _ stx => return stx[1].isStrLit?.getD "" }

/-- The reason `n` is opted out of the cost lint, if it is
(`@[leanto_cost_lint "<reason>"]`). -/
def costLintReason? (env : Environment) (n : Name) : Option String :=
  costLintAttr.getParam? env n

/-- Whether `n` carries `@[leanto]` or `@[leanto private]`. -/
def isTagged (env : Environment) (n : Name) : Bool :=
  (leantoAttr.getParam? env n).isSome

/-- Whether `n` is part of the generated API: tagged `@[leanto]`, not
`@[leanto private]`, and not a Lean `private` declaration. -/
def isPublic (env : Environment) (n : Name) : Bool :=
  leantoAttr.getParam? env n == some false && !isPrivateName n

/-- All declarations tagged `@[leanto]` (public or private) in `env`, sorted by name. -/
def exportedDecls (env : Environment) : Array Name :=
  -- (what the attribute has of each module, and not each constant that there is)
  let theirs := (Array.range env.header.moduleNames.size).flatMap fun i => (leantoAttr.ext.getModuleEntries env i).map (·.1)
  let own := (leantoAttr.ext.getState env).2.toList.toArray.map (·.1)
  ((theirs ++ own).filter fun n => env.contains n && isTagged env n).qsort Name.lt

/-! ## Models

A model is a folder of the Lean project: `Placement/Api.lean` and
`Placement/Internal.lean` are the model `Placement`. A module's folder is
everything before its last component, so `tests.fixtures.small.Fixtures.Models.A.Api` is in
model `tests.fixtures.small.Fixtures.Models.A`. A flat project (one module, `Logic`) is one
model: itself. Modules outside any model folder -- a single-component module
that is not the model `gen` was asked for, and every system module -- are
shared helpers: no model owns them, and any model may call them. -/

/-- The model `mod` (the gen target) itself belongs to: its folder, or the
module itself when the project is flat. -/
def targetModel (mod : Name) : Name :=
  if mod.components.length > 1 then mod.getPrefix else mod

/-- The model of a module, given the module `gen` was asked for (`target`):
its folder, or itself for a flat project's own module; `none` for a shared
helper module (outside any model folder, or a system module). -/
def modelOfModule (target : Name) (m : Name) : Option Name :=
  if [`Init, `Std, `Lean, `Leanto].contains m.getRoot then none
  else if m.components.length > 1 then some m.getPrefix
  else if m == target then some m else none

/-- The model a declaration belongs to, for a `gen` of `target`; `none` for a
shared helper. The refusal/summary wording for it: "Placement/ is a model: a
folder of the Lean project". -/
def modelOfDecl (env : Environment) (target n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind fun i =>
    (env.header.moduleNames[i.toNat]?).bind (modelOfModule target)

/-- The folder model of `n`'s declaring module, without a gen target: its
folder for a module in one, `none` for a shared helper or system module. -/
def declModel (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind fun i =>
    (env.header.moduleNames[i.toNat]?).bind fun m =>
      if [`Init, `Std, `Lean, `Leanto].contains m.getRoot then none
      else if m.components.length > 1 then some m.getPrefix else none

/-- Whether `n` belongs to `target`'s own model. -/
def ownModel (env : Environment) (target n : Name) : Bool :=
  modelOfDecl env target n == some (targetModel target)

/-- `target`'s own model's tagged declarations: what its `gen` exports. -/
def ownExportedDecls (env : Environment) (target : Name) : Array Name :=
  (exportedDecls env).filter (ownModel env target)

/-- How a refusal sentences a model: `"Placement/ is a model: a folder of the
Lean project"` (a flat project's model is its one module). -/
def modelWhy (target m : Name) : String :=
  if m.components.length > 1 then
    s!"{("/".intercalate (m.components.map toString))}/ is a model: a folder of the Lean project"
  else if m == target then s!"{m} is a model: the project's one module (a flat project)"
  else s!"{m}/ is a model: a folder of the Lean project"

end Leanto
