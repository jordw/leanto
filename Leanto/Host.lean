import Lean
import Leanto.Cli.Report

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

Lean `.olean` files and standard-library definitions vary between releases, so
the host must use the Lean version leanto was built against: checked when
leanto is compiled (below) and, for the standalone binary, against the host's
`lean-toolchain` before anything is imported.
-/

namespace Leanto.Host
open Lean System

/-- leanto's version (as in lakefile.toml). -/
def version : String := "0.14.0"

/-- The Lean release leanto is written against (as in lean-toolchain). -/
def leanVersion : String := "4.36.0"

def toolchain : String := s!"leanprover/lean4:v{leanVersion}"

def mismatch (found : String) : String :=
  s!"leanto {version} requires Lean {leanVersion} ({toolchain}), but this project uses {found}. " ++
  s!"Pin it: put `{toolchain}` in the project's lean-toolchain file " ++
  "(leanto loads `.olean` files built with that Lean release)."

-- A host project compiling leanto with another Lean fails here, with the
-- message above, instead of on version-specific stdlib differences.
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

/-! ## The command and the project's leanto are of one build

gen's proofs are made by the command and are about definitions that it loads from the project's build of leanto. If the two are of
different sources, Lean says so in its own way: a missing `.olean`, a feature that isn't supported, a type mismatch in the kernel.
`lake exe leanto` builds both. A binary that is run by itself can be older or newer than the library. -/

/-- What the command was built from (Leanto/Build.lean): each module, and the hashes of its source and its `.olean`. -/
initialize builtFrom : IO.Ref (List (String × Nat × Nat)) ← IO.mkRef []

/-- The package that the `.olean` was built in. -/
def packageOf (olean : FilePath) : FilePath := ((olean.toString.splitOn "/.lake/build/lib/lean/").headD "" : String)

/-- The hashes of a module's source and of its `.olean`, as this process finds them. -/
def hashes (m : Name) : IO (Option (UInt64 × UInt64)) := do
  try
    let olean ← findOLean m
    let src ← IO.FS.readBinFile (packageOf olean / ((m.toString.replace "." "/") ++ ".lean"))
    let built ← try pure (← IO.FS.readFile (olean.toString ++ ".hash")).hash catch _ => pure (← IO.FS.readBinFile olean).hash
    return some (src.hash, built)
  catch _ => return none

/-- Refuses a project whose leanto is of other sources than this command: a module of it with another source and another `.olean`. (Its
`.olean` alone may differ between machines, and a source alone in what Lean doesn't keep.) What the project hasn't built isn't looked at. -/
def sameBuild : IO Unit := do
  let mut differ : List String := []
  for (m, src, built) in ← builtFrom.get do
    if let some (s, b) ← hashes m.toName then
      if s.toNat != src && b.toNat != built then differ := m :: differ
  let some m := differ.getLast? | return
  let pkg := packageOf (← findOLean m.toName)
  let lines ← try IO.FS.lines (pkg / "lakefile.toml") catch _ => pure #[]
  let theirs := ((lines.find? (·.startsWith "version = \"")).map fun l => (l.splitOn "\"").getD 1 "?").getD "?"
  let more := if differ.length > 1 then s!" and {differ.length - 1} more" else ""
  throw <| IO.userError s!"this leanto ({version}, {← IO.appPath}) and the leanto that the project was built with ({theirs}, {pkg}) \
    are of different sources: {m}{more}. Nothing was done. Run `lake build Leanto leanto`, then `lake exe leanto`, which is always the \
    project's own; or use the standalone leanto of the version that the project's lakefile requires."

/-- Refuses a project that has no build of `m`, a module of leanto's that `command` loads. -/
def needs (m : Name) (command : String) : IO Unit := do
  let built ← try (← findOLean m).pathExists catch _ => pure false
  unless built do throw <| IO.userError s!"the project has no build of {m}, which `{command}` needs: run `lake build leanto`"

/-- Whether `m` is one of the modules leanto itself or the toolchain builds. -/
def isToolchainModule (m : Name) : Bool :=
  [`Init, `Std, `Lean, `Leanto, `Lake].contains m.getRoot

/-- The source file of project module `m` under `root`, if there is one. -/
def sourceOf? (root : FilePath) (m : Name) : IO (Option FilePath) := do
  if isToolchainModule m then return none
  let f := root / ((m.toString.replace "." "/") ++ ".lean")
  return if ← f.pathExists then some f else none

def olderThan (a b : IO.FS.SystemTime) : Bool :=
  a.sec < b.sec || (a.sec == b.sec && a.nsec < b.nsec)

/-- Run `lake build -q` on `targets` in `root`, leaving out the ones Lake says
are unknown targets (a module with a source under `root` that no library of
this workspace builds: Lake names one per run). Returns those; any other
failure throws with Lake's output (Lean's messages). -/
def lakeBuild (lake : String) (root : FilePath) (targets : Array String) : IO (Array String) := do
  let mut left := targets
  let mut unknown : Array String := #[]
  repeat
    if left.isEmpty then return unknown
    let out ← try
        IO.Process.output { cmd := lake, args := #["build", "-q"] ++ left, cwd := root }
      catch e =>
        throw <| IO.userError s!"leanto: cannot run `lake build` to bring the build up to date ({e}); run it yourself, or install the Lean toolchain"
    if out.exitCode == 0 then
      -- warnings of a module that was just rebuilt
      IO.eprint (← Leanto.Cli.Report.quiet out.stdout)
      IO.eprint (← Leanto.Cli.Report.quiet out.stderr)
      return unknown
    let text := out.stdout ++ out.stderr
    let now := left.filter fun t => (text.splitOn s!"unknown target `{t}`").length > 1
    if now.isEmpty then
      IO.eprint (← Leanto.Cli.Report.quiet out.stdout)
      IO.eprint (← Leanto.Cli.Report.quiet out.stderr)
      throw <| IO.userError s!"leanto: `lake build {" ".intercalate left.toList}` failed (exit {out.exitCode}): the source does not build, so nothing was checked"
    unknown := unknown ++ now
    left := left.filter (!now.contains ·)
  return unknown

/-- Rebuild the project's own modules `mods` and everything they import, with
Lake, so that what leanto then imports is the current source: an `.olean`
left by an earlier build must never stand for an edited file (a machine
check would pass against the old transition function). Lake's build with
nothing to do is fast. Only modules with a source file under `root` are
considered (leanto's and the toolchain's are not), and a root without a Lake
configuration is left alone. A build that fails throws, with Lake's output
(Lean's messages): a source that does not compile is never checked.

A module with a source under `root` that no library of the workspace builds
("unknown target") cannot be rebuilt by Lake. It, and what it imports under
`root` that Lake cannot build either, is used only if its `.olean` exists and
is rebuilt by the Lake of the package whose build holds its `.olean` (another
package of the project, such as a dev package); failing that, it is used only
if its `.olean` is newer than its source and than the `.olean` of every
project module it imports; otherwise this throws, naming the module and how to have a library build it. -/
def ensureBuilt (root : FilePath) (sysroot : FilePath) (mods : Array Name) : IO Unit := do
  unless (← (root / "lakefile.toml").pathExists) || (← (root / "lakefile.lean").pathExists) do return
  let mut targets : Array String := #[]
  for m in mods do
    if (← sourceOf? root m).isSome then
      unless targets.contains m.toString do targets := targets.push m.toString
  if targets.isEmpty then return
  let lake ← do
    if let some l ← IO.getEnv "LAKE" then pure l
    else
      let p := sysroot / "bin" / "lake"
      pure (if ← p.pathExists then p.toString else "lake")
  let mut unrooted ← lakeBuild lake root targets
  -- the project modules an unrooted module imports: Lake builds those it can
  let mut i := 0
  let mut seen : Array String := targets
  while i < unrooted.size do
    let m := unrooted[i]!
    i := i + 1
    let some olean ← try some <$> findOLean m.toName catch _ => pure none | continue
    unless ← olean.pathExists do continue
    let (data, _) ← readModuleData olean
    let mut more : Array String := #[]
    for imp in data.imports do
      if (← sourceOf? root imp.module).isSome && !seen.contains imp.module.toString then
        seen := seen.push imp.module.toString
        more := more.push imp.module.toString
    unrooted := unrooted ++ (← lakeBuild lake root more)
  -- a module this workspace cannot build may belong to another package that
  -- built its `.olean` (it sits in that package's `.lake/build`): that
  -- package's Lake can rebuild it, by content hashes as for any target
  let mut leftover : Array String := #[]
  for m in unrooted do
    let some olean ← try some <$> findOLean m.toName catch _ => pure none
      | leftover := leftover.push m; continue
    let owner := (olean.toString.splitOn "/.lake/build/lib/lean/").headD ""
    let ownerLake := (← (FilePath.mk owner / "lakefile.toml").pathExists) || (← (FilePath.mk owner / "lakefile.lean").pathExists)
    if owner.isEmpty || owner == olean.toString || !ownerLake ||
        (← IO.FS.realPath owner) == (← IO.FS.realPath root) then
      leftover := leftover.push m; continue
    if (← lakeBuild lake (FilePath.mk owner) #[m]).isEmpty then continue
    leftover := leftover.push m
  for m in leftover do
    let some src ← sourceOf? root m.toName | continue
    let fix := s!"{m} is not built by any library in the lakefile, so leanto cannot rebuild it. Add it to a lean_lib's `roots` or `globs` in {root / "lakefile.toml"} so that Lake builds it"
    let some olean ← try some <$> findOLean m.toName catch _ => pure none
      | throw <| IO.userError s!"leanto: {fix} (it has no built .olean either)."
    unless ← olean.pathExists do
      throw <| IO.userError s!"leanto: {fix} (it has no built .olean either)."
    let t := (← olean.metadata).modified
    if olderThan t (← src.metadata).modified then
      throw <| IO.userError s!"leanto: {fix}; its .olean ({olean}) is older than its source ({src}), so checking it would use a stale build."
    let (data, _) ← readModuleData olean
    for imp in data.imports do
      if (← sourceOf? root imp.module).isSome then
        if let some io ← try some <$> findOLean imp.module catch _ => pure none then
          if ← io.pathExists then
            if olderThan t (← io.metadata).modified then
              throw <| IO.userError s!"leanto: {fix}; its .olean ({olean}) is older than the .olean of {imp.module}, which it imports, so it was built against an older {imp.module} and checking it would use a stale build."

end Leanto.Host
