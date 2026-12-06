import Lean
import Leanto.Backend.Common
import Leanto.Backend.TS
import Leanto.Backend.Ruby
import Leanto.Backend.Python
import Leanto.Backend.Go
import Leanto.Backend.Java
import Leanto.Backend.Rust

/-!
# Module file paths: one Lean module, one generated file

Every backend writes a Lean module to a file whose path comes from the
module's name: Ruby, Python and Rust snake-case each component (`HTTPServer`
and `HttpServer` are both `http_server`), Go and Java lower-case directory
names, and TypeScript keeps the name as it is. Two modules whose names differ
only in case or underscores can then get one path, and the second file would
silently overwrite the first (audit/rs R6). File systems that ignore case
(macOS and Windows by default) also merge paths that differ only in case.

`leanto gen` rejects both before writing anything (`moduleClash`,
`fileClash`), naming the two Lean modules, as `Leanto.Lower` does for fields
and functions whose names differ only in case or underscores.
-/

namespace Leanto.Backend.Paths

open Lean (Name)

/-- The file `leanto gen --to <lang>` writes module `m` to (relative to
`--out`). Python writes a module that is also a package to
`<path>/__init__.py`, which is the same directory: `<path>.py` keys it. -/
def moduleFile (lang : String) (m : Name) : String :=
  match lang with
  | "rb" => "/".intercalate (m.components.map (Common.snake ∘ Common.sanitize ∘ (·.toString))) ++ ".rb"
  | "py" => "/".intercalate (Python.moduleParts m) ++ ".py"
  | "go" => s!"{Go.pkgDir m}/{Go.pkgName m}.go"
  | "java" => Java.modulePath m
  | "rs" => Rust.modFile m
  | _ => TS.modulePath m

def langName : String → String
  | "rb" => "Ruby" | "py" => "Python" | "go" => "Go" | "java" => "Java" | "rs" => "Rust"
  | _ => "TypeScript"

/-- The key two paths share when one file system would make them one file:
equal, or equal but for case (macOS, Windows). -/
def fsKey (p : String) : String := p.toLower

/-- Why modules `a` and `b` clash at files `p` and `q` (same `fsKey`). -/
def clashWhy (a b : Name) (p q : String) : String :=
  let norm (n : Name) := (n.toString.replace "_" "").toLower
  if p != q then
    s!"map to `{p}` and `{q}`, one file on case-insensitive file systems (macOS, Windows)"
  else if norm a == norm b then
    s!"both map to `{p}`: their names differ only in case or underscores, which generated file names do not keep apart"
  else s!"both map to `{p}`"

/-- An error if two of `mods` get one generated file in `lang` (after the
target's renaming, or but for case). -/
def moduleClash (lang : String) (mods : Array Name) : Option String := Id.run do
  let mut seen : Std.HashMap String (Name × String) := {}
  for m in mods do
    let p := moduleFile lang m
    if let some (prev, q) := seen.get? (fsKey p) then
      if prev != m then
        return some s!"modules `{prev}` and `{m}` in generated {langName lang} {clashWhy prev m q p}; rename one of them"
    else
      seen := seen.insert (fsKey p) (m, p)
  return none

/-- An error if two files of one `leanto gen` run (modules, runtime, codecs)
get one path, or one but for case: e.g. a top-level module `Runtime` and
Ruby's own `runtime.rb`. The modules writing them are named. -/
def fileClash (lang : String) (mods : Array Name) (files : Array String) : Option String := Id.run do
  let writers (p : String) : List String :=
    let isFile (m : Name) :=
      let f := moduleFile lang m
      [f, String.ofList (f.toList.take (f.length - 3)) ++ "/__init__.py"].any (·.toLower == p.toLower)
    (mods.filter isFile).toList.map (s!"module `{·}`")
  let mut seen : Std.HashMap String String := {}
  for p in files do
    if let some q := seen.get? (fsKey p) then
      let ws := writers q
      -- the files no module writes are leanto's own (runtime, codecs, lib.rs)
      let ws := ws ++ List.replicate (2 - min 2 ws.length) "leanto itself"
      let what := if p == q then s!"`{p}` is written twice"
        else s!"`{q}` and `{p}` are one file on case-insensitive file systems (macOS, Windows)"
      return some s!"in generated {langName lang}, {what}: by {" and by ".intercalate ws}; rename the module"
    seen := seen.insert (fsKey p) p
  return none

end Leanto.Backend.Paths
