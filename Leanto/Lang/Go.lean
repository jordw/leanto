import Leanto.Lang
import Leanto.Backend.Go

/-! # `leanto gen --to go` (Leanto/Lang.lean) -/

namespace Leanto.Langs

open Lean (Name)
open Leanto.Backend

/-- The runtime as a package (`--runtime package`): `f` drops the files
the package provides. -/
private def pkg (o : GenOptions) (f : Array (String × String) → Array (String × String))
    (files : Array (String × String)) : Array (String × String) :=
  if o.runtime.getD .file == .package then f files else files

def go : Lang where
  code := "go"
  name := "Go"
  moduleFile m := s!"{Go.pkgDir m}/{Go.pkgName m}.go"
  emit _ o mods := do
    let (errs, warns) := Go.nameDiagnostics mods (!o.noCodecs)
    for w in warns do IO.eprintln w
    for e in errs do IO.eprintln e
    if !errs.isEmpty then return .error 1
    -- `--no-go-mod`: the packages belong to the host's own Go module, whose
    -- path `--module` extends (no nested module)
    return .ok <| (Go.generate mods (o.goModule.getD "leanto.gen") (!o.noCodecs) (o.runtime.getD .file)).filter
      fun (p, _) => !(o.noGoMod && p == "go.mod")

end Leanto.Langs
