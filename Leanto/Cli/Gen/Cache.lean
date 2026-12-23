import Leanto.Cli.Gen.Target
import Leanto.Schema.Schema

/-! What `leanto gen` proved before, and needn't again. -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-!
## The gen cache

A gen's proved output depends only on what it reads: the leanto binary (the
translator, the printers and the bundled runtimes, all compiled in), the Lean
toolchain, the compiled modules it imports (each `.olean`, as Lake's
`.olean.hash` names it), those its `--proofs` modules import (the contracts in
the comments come from them) and its options. No other module of the project is
in the key, so changing one model does not prove another again. `leanto gen` keeps what a successful
proof was about under a hash of those, in `.lake/leanto-gen-cache/`, and a gen with the same hash
doesn't prove again. It does translate and print again, which takes little, and an entry counts only if
it holds what that gives, to the byte: what is written never comes from the cache, and an entry that was
changed, or is of other code, is proved again. (That a gen which proved it wrote the entry is taken from
the directory: who can write there can say so, of the code that gen makes.) Not cached:
`--check` (it reads files the key does not cover).
`LEANTO_GEN_CACHE=0` turns it off. A gen with `LEANTO_KERNEL=skip` (bin/test's default) has keys of
its own, so it never serves a gen the kernel checks.
-/

/-- What a proof produced: per target, the functions proved and the files; and what the summary
line counts. -/
structure Cached where
  /-- Per target: the translated functions, the files, and each exported function's public
  name by its Lean name (what `--emit-schema` reads, on a cache hit too). -/
  results : List (Nat × List (String × String) × List (String × String × List String))
  roots : Nat
  /-- The `--proofs` guarantees `--emit-schema` reports (cached with the proof). -/
  guarantees : List Leanto.Schema.Guarantee := []
  deriving Lean.ToJson, Lean.FromJson

/-- `LEANTO_GEN_CACHE_DIR`, or the project's `.lake/leanto-gen-cache`. Projects may share one: the
key holds everything a gen reads, so a gen in another project with the same inputs is the same. -/
def cacheDir : IO System.FilePath := do
  return (← IO.getEnv "LEANTO_GEN_CACHE_DIR").map System.FilePath.mk |>.getD (".lake" / "leanto-gen-cache")

def readCached (f : System.FilePath) : IO (Option Cached) := do
  if !(← f.pathExists) then return none
  return ((Lean.Json.parse (← IO.FS.readFile f)).bind Lean.FromJson.fromJson?).toOption

/-- A temporary file of this process's own, then a rename: gens sharing the directory never see half a file. A cache that can't be
written is no error. -/
def writeCached (f : System.FilePath) (c : Cached) : IO Unit := do
  try
    if let some dir := f.parent then IO.FS.createDirAll dir
    let tmp := f.toString ++ s!".{← IO.Process.getPID}.tmp"
    IO.FS.writeFile tmp (Lean.ToJson.toJson c).compress
    IO.FS.rename tmp f
  catch _ => pure ()

/-- A compiled module's hash: what Lake's `.olean.hash` says, else the `.olean`'s own bytes. -/
def oleanHash (f : System.FilePath) : IO String :=
  try IO.FS.readFile (f.toString ++ ".hash") catch _ => pure (toString (← IO.FS.readBinFile f).hash)

/-- The cache key: a hash of everything a gen reads (above), or none if this gen is not cached. -/
def cacheKey (sysroot : System.FilePath) (env : Environment) (mod : Name) (args : List String) (o : Opts) :
    IO (Option String) := do
  if o.verify || o.certificate.isSome || (← IO.getEnv "LEANTO_GEN_CACHE") == some "0" then return none
  -- a gen whose kernel checks were skipped (LEANTO_KERNEL=skip) is kept under keys of its own: it
  -- is served only to another such gen, never to one the kernel checks
  let kernel := (← IO.getEnv "LEANTO_KERNEL").getD "check"
  if o.contract.checkBlocks then return none
  let exe ← IO.FS.readBinFile (← IO.appPath)
  -- the contracts in the comments come from the specs and proofs (`--proofs`), which the code does
  -- not import: brought up to date with their sources first, as `contractsFor` does before it
  -- imports them, so the key never names an older build of them
  let root := (← Leanto.Cli.rootRef.get).getD "."
  let some proofMods ← (try some <$> o.contract.proofs.toArray.flatMapM (Leanto.Cli.expandModule root) catch _ => pure none)
    | return none
  unless proofMods.isEmpty do Leanto.Cli.refreshBuild sysroot (#[mod] ++ proofMods)
  let mut a : UInt64 := mixHash exe.hash exe.size.toUInt64
  let mut b : UInt64 := mixHash (hash Lean.githash) (hash (kernel :: toString mod :: args))
  -- which modules are listed, not only what they hold: only a listed module's specs count
  b := mixHash b (hash proofMods.toList)
  -- what the gen imported and what `contractsFor` will: those modules and all they import,
  -- directly or not
  let mut seen : NameSet := {}
  let mut stack : Array Name := proofMods ++ env.header.moduleNames
  while let some m := stack.back? do
    stack := stack.pop
    if seen.contains m then continue
    seen := seen.insert m
    let some f ← (try some <$> findOLean m catch _ => pure none) | return none
    if f.toString.startsWith sysroot.toString then continue
    unless ← f.pathExists do return none
    -- a module in Lean's module system keeps its proofs and positions in files beside its `.olean`
    for g in [f, f.addExtension "server", f.addExtension "private"] do
      if g != f && !(← g.pathExists) then continue
      let h ← oleanHash g
      a := mixHash a (hash (m, h))
      b := mixHash (hash (h, m)) b
    let (data, _) ← readModuleData f
    stack := stack ++ data.imports.map (·.module)
  return some s!"{a}-{b}"

end Leanto.Cli.Gen
