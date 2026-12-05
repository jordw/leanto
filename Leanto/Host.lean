import Lean

/-!
# Running leanto against a host Lean project

leanto reads the `.olean` files of the project that tagged the declarations.
`lake exe leanto` (run in the host project) gets the search path from Lake.
The standalone binary (`bin/release`) finds it itself: the project root is
the current directory or `--root <dir>`, its build output is
`<root>/.lake/build/lib/lean`, its dependencies' (leanto's own among them)
the same under each package directory in `<root>/lake-manifest.json`, and Init/Std/Lean come from
the Lean toolchain (`LEAN_SYSROOT`, or `lean --print-prefix` run in the root,
so elan picks the root's `lean-toolchain`).

leanto's frontend reads Lean compiler internals (LCNF) that change between
releases, so the host must use exactly the Lean version leanto was written
for: checked when leanto is compiled (below) and, for the standalone binary,
against the host's `lean-toolchain` before anything is imported.
-/

namespace Leanto.Host
open Lean System

/-- leanto's version (as in lakefile.toml). -/
def version : String := "0.2.0"

/-- The npm package the TypeScript runtime is published as (`leanto gen --to ts
--ts-runtime package` imports it). Its version is always `version`: checked
when leanto is compiled (Leanto/Backend/TSPackage.lean), and by generated
code when it is type-checked and loaded (`rt.requireVersion`). -/
def tsRuntimePackage : String := "@leanto/runtime"

/-- leanto's repository, where every runtime is installed from (docs/guide.md,
"Install the runtime"; Leanto/Backend/Runtime.lean). -/
def repository : String := "github.com/jordw/leanto"

/-- The Go module of the runtime (runtime/go/go.mod), tagged
`runtime/go/v<version>` by the release workflow. -/
def goRuntimeModule : String := s!"{repository}/runtime/go"

/-- The Rust runtime crate (runtime/rs/Cargo.toml). -/
def rsRuntimeCrate : String := "leanto-rt"

/-- The Lean release leanto is written against (as in lean-toolchain). -/
def leanVersion : String := "4.36.0"

def toolchain : String := s!"leanprover/lean4:v{leanVersion}"

def mismatch (found : String) : String :=
  s!"leanto {version} requires Lean {leanVersion} ({toolchain}), but this project uses {found}. " ++
  s!"Pin it: put `{toolchain}` in the project's lean-toolchain file " ++
  "(leanto reads Lean compiler internals that change between releases)."

-- A host project compiling leanto with another Lean fails here, with the
-- message above, instead of (only) in the compiler internals leanto uses.
open Elab Command in
run_cmd do
  unless Lean.versionString == leanVersion do
    throwError mismatch Lean.versionString

/-- The spellings of `toolchain` a `lean-toolchain` file may use: elan
resolves each of them to leanprover/lean4's release v{leanVersion}. -/
def toolchainSpellings : List String :=
  [toolchain, s!"leanprover/lean4:{leanVersion}", s!"v{leanVersion}", leanVersion]

/-- Whether a `lean-toolchain` file's contents name exactly `toolchain`.
Only the spellings above are accepted, so a file naming another origin
(`someone/lean4:v{leanVersion}`, which elan would download and run from
someone's GitHub releases) is refused, even though its version matches. -/
def toolchainOk (contents : String) : Bool :=
  toolchainSpellings.contains contents.trimAscii.copy

/-- What a `lean-toolchain` file names, for an error message: its first line,
at most 100 characters, control characters (terminal escapes) as `?`. -/
def toolchainShown (contents : String) : String :=
  let line := (contents.trimAscii.copy.splitOn "\n").headD ""
  let line := line.map fun c => if c.toNat < 32 || c.toNat == 127 then '?' else c
  if line.length > 100 then (line.take 100).toString ++ "…" else line

/-- The directories of the Lake packages the project at `root` depends on
(transitively), from its `lake-manifest.json`: a `path` package is at its
`dir` (relative to `root`), a `git` package in the packages directory. -/
def packageDirs (root : FilePath) : IO (Array FilePath) := do
  let file := root / "lake-manifest.json"
  unless ← file.pathExists do return #[]
  let some j := (Json.parse (← IO.FS.readFile file)).toOption
    | throw <| IO.userError s!"{file}: not JSON"
  let pkgsDir := (j.getObjValAs? String "packagesDir").toOption.getD ".lake/packages"
  let pkgs := (j.getObjValAs? (Array Json) "packages").toOption.getD #[]
  return pkgs.filterMap fun p =>
    match p.getObjValAs? String "type", p.getObjValAs? String "dir", p.getObjValAs? String "name" with
    | .ok "path", .ok dir, _ => some (root / dir)
    | _, _, .ok name => some (root / pkgsDir / name)
    | _, _, _ => none

/-- The build output of the project at `root` and of its Lake packages. -/
def projectSearchPath (root : FilePath) : IO System.SearchPath := do
  let lib (dir : FilePath) := dir / ".lake" / "build" / "lib" / "lean"
  let mut sp := []
  for dir in #[root] ++ (← packageDirs root) do
    if ← (lib dir).isDir then sp := sp ++ [lib dir]
  return sp

/-- The Lean sysroot for the project at `root`: `LEAN_SYSROOT` (set by Lake),
else `lean --print-prefix` run in `root`. -/
def sysroot (root : FilePath) : IO FilePath := do
  if let some r ← IO.getEnv "LEAN_SYSROOT" then return r
  try
    -- ELAN_TOOLCHAIN: elan runs exactly leanto's toolchain, whatever
    -- lean-toolchain files (the root's, or a parent directory's when the
    -- root has none) or overrides say, so it never downloads or runs one
    -- they name. A `lean` that is not elan ignores it.
    let out ← IO.Process.run { cmd := "lean", args := #["--print-prefix"], cwd := root,
                               env := #[("ELAN_TOOLCHAIN", some toolchain)] }
    return out.trimAscii.copy
  catch e =>
    throw <| IO.userError s!"leanto needs the Lean toolchain ({toolchain}) to read Init and Std: \
      `lean --print-prefix` failed ({e}). Install elan, or set LEAN_SYSROOT."

/-- Check the host project's toolchain and return the sysroot and the search
path to import its modules with. -/
def setup (root? : Option FilePath) : IO (FilePath × System.SearchPath) := do
  let root ← match root? with | some r => pure r | none => IO.currentDir
  if let some r := root? then
    unless ← r.isDir do throw <| IO.userError s!"--root {r}: not a directory"
  let tc := root / "lean-toolchain"
  if ← tc.pathExists then
    let contents ← IO.FS.readFile tc
    unless toolchainOk contents do throw <| IO.userError (mismatch (toolchainShown contents))
  -- No lean-toolchain but LEAN_PATH set: run by Lake (`lake env`, `lake exe`)
  -- or a user's own setup, which chose the Lean; there is nothing to check
  -- here. `sysroot` still never lets elan pick a toolchain from files.
  else if (← IO.getEnv "LEAN_PATH").isNone then
    throw <| IO.userError s!"{root} is not a Lean project (no lean-toolchain): run leanto in \
      the host Lean project's directory, or pass --root <dir>"
  return (← sysroot root, ← projectSearchPath root)

end Leanto.Host
