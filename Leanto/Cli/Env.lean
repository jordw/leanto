import Lean
import Leanto
import Leanto.Contract

/-! Shared CLI environment setup, usage text, and module-loading helpers. -/
open Lean

namespace Leanto.Cli

def usage : String :=
  "usage: leanto [--root <dir>] <command>            <dir>: the host Lean project (default: .)
       leanto --version
       leanto gen <Module> --to ts|rb|py|go|rs|java --out <dir> [options]
                                                  the code of the module's @[leanto] functions, each
                                                  proved to return what the Lean returns (leanto gen --help)
       leanto verify <Module> <gen's options>     prove it again without the cache, and compare the files in --out to the byte
       leanto list <Module>                       list declarations tagged @[leanto]
       leanto check <Module|Dir>...               every Spec.* has a proof without sorry or extra axioms,
                                                  and every @[leanto_machine] in the named modules runs
                                                  (Leanto.Machine: BFS over the bounded model, certificates
                                                  re-checked); both parts always run, exit 1 if either fails
                                                  (a failing machine prints the shortest trace), exit 3 if a
                                                  machine is INCONCLUSIVE (bound), exit 2 on usage errors
       leanto summary <Module|Dir>...             Markdown summary of the specs, for a PR description
       leanto schema diff <old.json> <new.json>  incompatible changes exit 1, additions exit 0
       leanto lint [--to <lang>]... [Model|Module...]
                                                  whether gen can translate the rules, and if not, why and
                                                  where: in seconds, before there is a spec or a proof
       leanto api --lang <lang> [Model|Module...] what a host calls, as the generated code declares it
       leanto api <schema.json>                   each operation's inputs, output, guarantees, targets
       leanto eval <Module> <expr> [<file.json>|-]... [--timeout SECONDS]
                                                  print <expr>'s value as JSON, applied to arguments
                                                  decoded from the files (- is stdin)
       leanto eval <Module> --batch [<file.jsonl>|-] [--timeout SECONDS]
                                                  many values from one run: a line {\"expr\": \"…\", \"args\": […]}
                                                  each, and a line of JSON for each
       leanto models [check|update] [Model...]  the model convention (leanto.toml): list, check or
                                                  update every model (leanto models --help)
       leanto machines check [--tier routine|extended] [--jobs N] [Machine...]
                                                  the machines convention: run the machines discovered
                                                  in <Model>/Machine.lean and Machines/<Name>/Machine.lean
                                                  (routine tier by default; extended includes routine;
                                                  @[leanto_mutant] machines pass only by failing as
                                                  expected; exit 0/1/3 as `leanto check`)
       leanto model new <Name>                  a new model folder, its lakefile entry, generated
       leanto init [options]                      set up a Lean project for leanto in a host
                                                  repository (leanto init --help)"

/-- What `gen` prints about each public function's specs (`--proofs` and the rest). -/
structure ContractOptions where
  /-- `--proofs <Module|Dir>...`: the spec and proof modules. -/
  proofs : List String := []
  /-- `--require-spec[=one|any|all]`: a public function that does not meet it is an error. -/
  requireSpec : Option Leanto.Contract.Gate := none
  /-- `--check`: write nothing; fail when a contract block already in `--out` differs. -/
  checkBlocks : Bool := false

initialize rootRef : IO.Ref (Option System.FilePath) ← IO.mkRef none

/-- The environment `contractsFor` imports (the module and its `--proofs`
modules), kept for the jobs of one batch: an imported environment is never
freed, so one import per `--proofs` job would add 1.6 GB each (the batch
process was killed, exit 137). Keyed by the module list it imported. -/
initialize proofsEnvCache : IO.Ref (Option (Array Name × Environment)) ← IO.mkRef none
/-- The trust level leanto imports with: 0, so any declaration leanto itself
adds to the environment is checked by the kernel. (Imported declarations are
never re-checked by `importModules`, at any trust level: `leanto check`
trusts the `.olean` files `lake build` wrote.) -/
def trustLevel : UInt32 := 0

/-- Bring the build of `mods` (and what they import) up to date with the source
before anything is imported: see `Leanto.Host.ensureBuilt`. And refuse a build with another leanto (`Leanto.Host.sameBuild`). -/
def refreshBuild (sysroot : System.FilePath) (mods : Array Name) : IO Unit := do
  Leanto.Host.ensureBuilt ((← rootRef.get).getD ".") sysroot mods
  Leanto.Host.sameBuild

/-- Import `mod` with environment extensions loaded: without `loadExts`, the
`@[leanto]` attribute, matcher info, instances and equation lemmas are missing. -/
unsafe def loadEnv (mod : Name) : IO Environment := do
  let (sysroot, sp) ← Leanto.Host.setup (← rootRef.get)
  initSearchPath sysroot sp
  refreshBuild sysroot #[mod]
  enableInitializersExecution
  importModules #[{ module := mod }] {} (trustLevel := trustLevel) (loadExts := true)

/-- An environment with `imports`, and what is loaded then. What `s` has already isn't loaded again: a file that is mapped into memory
can't be mapped a second time at the address that it was made for, and takes several times as long. -/
unsafe def importMore (s : ImportState) (imports : Array Name) : IO (Environment × ImportState) := do
  -- (importing clears it again)
  enableInitializersExecution
  let imports := imports.map ({ module := · })
  withImporting do
    let (_, s) ← importModulesCore imports |>.run s
    return (← finalizeImport s imports {} trustLevel (leakEnv := false) (loadExts := true), s)

def runCore (env : Environment) (x : CoreM α) : IO α := do
  let (a, _) ← x.toIO { fileName := "<leanto>", fileMap := default } { env }
  return a


end Leanto.Cli
