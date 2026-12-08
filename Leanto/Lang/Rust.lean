import Leanto.Lang
import Leanto.Backend.Rust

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
  emit mod o mods := return .ok <| pkg o Runtime.rust (Rust.generate mod mods (codecs := !o.noCodecs) (borrow := o.borrowParams))

end Leanto.Langs
