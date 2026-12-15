import Leanto.Lang
import Leanto.Backend.Rust
import Leanto.EndToEnd.Rust

/-! # `leanto gen --to rs` (Leanto/Lang.lean) -/

namespace Leanto.Langs

open Lean (Name)
open Leanto.Backend

/-- The runtime as a package (`--runtime package`): `f` drops the files
the package provides. -/
private def pkg (o : GenOptions) (f : Array (String × String) → Array (String × String))
    (files : Array (String × String)) : Array (String × String) :=
  if o.runtime.getD .file == .package then f files else files

def rs : Lang where
  code := "rs"
  name := "Rust"
  moduleFile := Rust.modFile
  emit mod o mods := do
    -- the runtime crate (`--runtime package`) has no API JSON helpers
    if o.jsonApi && o.runtime.getD .file == .package then
      IO.eprintln "error: Rust: --json api needs the runtime as a file (--runtime file): the leanto-runtime crate has no API JSON helpers (rt::api_decode and the api codecs)"
      return .error 1
    let (files, log, _) := Rust.generateLog mod mods (codecs := !o.noCodecs) (borrow := o.borrowParams)
      (api := o.jsonApi)
    -- `LEANTO_RS_AST_LOG=<file>`: append what the tree builder did with each function
    -- (tests/rs-ast, docs/findings.md); no effect on the output
    if let some path := (← IO.getEnv "LEANTO_RS_AST_LOG") then
      let h ← IO.FS.Handle.mk path .append
      for l in log do h.putStrLn l
    return .ok <| pkg o Runtime.rust files
  endToEnd := some fun mod o mods plain fns =>
    let (_, log, trees) := Rust.generateLog mod mods (codecs := !o.noCodecs) (borrow := o.borrowParams)
      (api := o.jsonApi)
    Leanto.EndToEnd.rsGaps trees log plain fns

end Leanto.Langs
