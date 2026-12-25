import Lean

/-!
# Go: package paths and the Go version generated code needs

The part of the Go backend that `leanto init` needs too (the import path of
the root module's package, the `go` line a host's go.mod must have), in a
module of its own so that `leanto-init` and the other languages' commands do
not build the whole backend.
-/

namespace Leanto.Backend.Go

open Lean (Name)

/-- The oldest Go generated code builds with (its go.mod's `go` line). -/
def goVersion : String := "1.24"

/-- `s` with every character but letters, digits and `_` replaced by `_`. -/
def sanitize (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')

/-- A directory name for one component of a Lean module name. -/
def pathComp (c : String) : String :=
  let s := (sanitize c).toLower
  let s := match s.toList with
    | c :: _ => if c.isAlpha then s else "x" ++ s
    | [] => "x"
  if ["internal", "vendor", "testdata"].contains s then s ++ "_" else s

/-- The functions of Lean's library (the module `Lean`): generated code
calls them across packages, so they are exported, and some are owned
variants that update an argument in place (Leanto/Own.lean). They go to a
package under `internal/`, which host code outside the generated module
cannot import; the library's types (`Ordering`, `BEq`), which hosts use,
stay in package `lean`. -/
def leanFns : Name := .str .anonymous "leanto internal: Lean's functions"

/-- The package directory of a Lean module, relative to the module root. -/
def pkgDir (m : Name) : String :=
  if m == leanFns then "internal/leanfn" else
  -- `rt/` and `lean/` at the top are the runtime's and Lean's library's
  -- (the module `Lean`)
  let comps := m.components.map (pathComp ·.toString)
  let top := m.components.head?.map (·.toString)
  let comps := match comps with
    | c :: rest => (if c == "rt" || (c == "lean" && top != some "Lean") then c ++ "_" else c) :: rest
    | [] => []
  "/".intercalate comps

end Leanto.Backend.Go
