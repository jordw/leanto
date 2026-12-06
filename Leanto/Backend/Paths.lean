import Lean
import Leanto.Backend.Common
import Leanto.Backend.PathCheck
import Leanto.Lang.TS
import Leanto.Lang.Ruby
import Leanto.Lang.Python
import Leanto.Lang.Go
import Leanto.Lang.Java
import Leanto.Lang.Rust

/-!
# Module file paths in every language

`moduleFile` for each language (Leanto/Lang/), and `moduleClash`/`fileClash` by language
name (the checks themselves, and why: Leanto/Backend/PathCheck.lean).
-/

namespace Leanto.Backend.Paths

open Lean (Name)

/-- The file `leanto gen --to <lang>` writes module `m` to (relative to
`--out`). Python writes a module that is also a package to
`<path>/__init__.py`, which is the same directory: `<path>.py` keys it. -/
def moduleFile (lang : String) (m : Name) : String :=
  match lang with
  | "rb" => Langs.rb.moduleFile m
  | "py" => Langs.py.moduleFile m
  | "go" => Langs.go.moduleFile m
  | "java" => Langs.java.moduleFile m
  | "rs" => Langs.rs.moduleFile m
  | _ => Langs.ts.moduleFile m

def langName : String → String
  | "rb" => "Ruby" | "py" => "Python" | "go" => "Go" | "java" => "Java" | "rs" => "Rust"
  | _ => "TypeScript"

/-- An error if two of `mods` get one generated file in `lang`
(`moduleClashBy`, Leanto/Backend/PathCheck.lean). -/
def moduleClash (lang : String) (mods : Array Name) : Option String :=
  moduleClashBy (langName lang) (moduleFile lang) mods

/-- An error if two files of one `leanto gen --to <lang>` run get one path
(`fileClashBy`). -/
def fileClash (lang : String) (mods : Array Name) (files : Array String) : Option String :=
  fileClashBy (langName lang) (moduleFile lang) mods files

end Leanto.Backend.Paths
