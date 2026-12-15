import Leanto.Lang
import Leanto.Backend.TSCodec
import Leanto.Backend.TSPackage
import Leanto.EndToEnd.TS

/-! # `leanto gen --to ts` (Leanto/Lang.lean) -/

namespace Leanto.Langs

open Lean (Name)
open Leanto.Backend

/-- The runtime as a package (`--runtime package`): `f` drops the files
the package provides. -/
private def pkg (o : GenOptions) (f : Array (String × String) → Array (String × String))
    (files : Array (String × String)) : Array (String × String) :=
  if o.runtime.getD .file == .package then f files else files

def ts : Lang where
  code := "ts"
  name := "TypeScript"
  moduleFile := TS.modulePath
  optionsOk o := (o.tsImports.map TSImports.ImportStyle.ofString?).all Option.isSome
  emit _ o mods := do
    -- the npm runtime package (`--runtime package`) has no API JSON helpers
    if o.jsonApi && o.runtime.getD .file == .package then
      IO.eprintln "error: TypeScript: --json api needs the runtime as a file (--runtime file): the npm runtime package has no API JSON helpers (rt.parseApiJson and the API codecs)"
      return .error 1
    -- a form the syntax tree cannot express refuses the module, located (TS.lean, `refuse`)
    let errs := TS.refusals mods
    unless errs.isEmpty do
      for e in errs do IO.eprintln e
      return .error 1
    let style := (o.tsImports.bind TSImports.ImportStyle.ofString?).getD .ts
    return .ok <| TSPackage.apply (o.runtime.getD .file) (TSCodec.generate mods style (!o.noCodecs) o.jsonApi)
  endToEnd := some fun _ _ mods plain fns => Leanto.EndToEnd.tsGaps mods plain fns

end Leanto.Langs
