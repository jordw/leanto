import Leanto.Lang
import Leanto.Backend.Python

/-! # `leanto gen --to py` (Leanto/Lang.lean) -/

namespace Leanto.Langs

open Lean (Name)
open Leanto.Backend

/-- The runtime as a package (`--runtime package`): `f` drops the files
the package provides. -/
private def pkg (o : GenOptions) (f : Array (String × String) → Array (String × String))
    (files : Array (String × String)) : Array (String × String) :=
  if o.runtime.getD .file == .package then f files else files

def py : Lang where
  code := "py"
  name := "Python"
  moduleFile m := "/".intercalate (Python.moduleParts m) ++ ".py"
  emit _ o mods := do
    -- the installed runtime package (`--runtime package`) has no API JSON helpers
    if o.jsonApi && o.runtime.getD .file == .package then
      IO.eprintln "error: Python: --json api needs the runtime as a file (--runtime file): the installed runtime package has no API JSON helpers (api_parse_json and the API codecs)"
      return .error 1
    return .ok <| pkg o Runtime.python (Python.generate mods (!o.noCodecs) o.jsonApi)

end Leanto.Langs
