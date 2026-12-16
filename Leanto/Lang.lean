import Lean
import Leanto.IR
import Leanto.Backend.Runtime
import Leanto.ContractData
import Leanto.IR.Value

/-!
# A language `leanto gen` can generate

The command line (Leanto/Cli.lean) knows no backend: each executable passes
it the languages it was built with (`Lang`, one per backend in
Leanto/Lang/). `leanto` has all six; `leanto-ts`, `leanto-rb`, `leanto-py`,
`leanto-go`, `leanto-rs` and `leanto-java` one each, so that a host project
builds only its own language's backend (`leanto init` uses those).
-/

namespace Leanto

/-- `leanto gen` options, in any order, each at most once (parsed by
`Leanto.Cli.genOptions`; values a language checks itself are kept as text). -/
structure GenOptions where
  runtime : Option Leanto.Backend.Runtime.RuntimeMode := none
  tsImports : Option String := none
  goModule : Option String := none
  rbNamespace : Option String := none
  javaPackage : Option String := none
  noGoMod : Bool := false
  noCodecs : Bool := false
  /-- `--json api`: also generate the API JSON codecs (`<T>ApiCodec` etc.,
  docs/proposals/api-json.md), beside the canonical ones. Without it the
  output is unchanged. -/
  jsonApi : Bool := false
  /-- Rust only: emit read-only parameters by reference (`&T`, `&str`)
  instead of by value. Off by default (the by-value ABI); backend/Rust
  computes the borrow decision only when this is set. -/
  borrowParams : Bool := false
  /-- `--cost-lint=warn|error|off`: the cost lint's severity
  (`Leanto/CostLint.lean`). `warn` (the default) prints a warning per
  hit and generates as usual; `error` prints the hits as errors and
  writes nothing (exit 1); `off` disables the lint. -/
  costLint : String := "warn"
  /-- `--proofs <Module|Dir>...`: the spec and proof modules; `gen` prints
  each public function's contract in its doc comment
  (proposals/rpc-interface.md, Leanto/Contract.lean). Without it the output
  is unchanged. -/
  proofs : List String := []
  /-- `--explored <File|Dir>...`: exploration records (`leanto explore
  --record`) the contract may read (M2). -/
  explored : List String := []
  /-- `--require-spec` (`one`), `--require-spec=any` or `--require-spec=all`
  (Leanto.Contract.Gate): a public function that does not meet it is an error. -/
  requireSpec : Option Leanto.Contract.Gate := none
  /-- `--check`: write nothing; fail when a contract block already in `--out`
  differs from the one that would be generated. -/
  checkBlocks : Bool := false
  /-- `--validate`: prove each exported function's translation (the plain IR's
  typed transcription equals the function, Leanto/Validate.lean) and print the
  verdict as a line of its doc comment: `leanto: translation proved …` or
  `leanto: translation tested only (…)`. Without it the output is unchanged. -/
  validate : Bool := false
  /-- `--require-proved` (implies `validate`): an exported function that is not
  proved end to end for the language (Leanto/EndToEnd.lean) is an error, with
  its location and the first link that fails; nothing is written. Every
  language but TypeScript and Rust refuses every function (no backend proof). -/
  requireProved : Bool := false
  /-- `--e2e-count <dir>` (implies `validate`; tests/e2e/coverage.sh): the end-to-end
  measurement. Each exported function's link-1 verdict comes from the cache in
  `<dir>` where its key matches (Leanto/E2eCache.lean), the gap log
  (`LEANTO_E2E_LOG`) is written, and nothing else is: no generated code, so
  no label ever comes from the cache. -/
  e2eCount : Option String := none

/-- The languages that implement `--json api` (their `Lang` emits the API
codecs with `jsonApi` set). Any other language refuses the flag. -/
def apiLanguages : List String := ["ts", "py", "rb", "go", "java", "rs"]

structure Lang where
  /-- What `--to` names: `ts`, `rb`, `py`, `go`, `rs`, `java`. -/
  code : String
  /-- `TypeScript`, `Ruby`, ... -/
  name : String
  /-- The file module `m` is written to, relative to `--out`. -/
  moduleFile : Lean.Name → String
  /-- Whether the options' values suit this language (else: usage, exit 2). -/
  optionsOk : GenOptions → Bool := fun _ => true
  /-- Checks before anything is lowered: an exit code to stop with. -/
  prepare : GenOptions → IO (Option UInt32) := fun _ => pure none
  /-- The files for `mods` (after the passes every language shares), or
  the exit code, its reasons printed. -/
  emit : Lean.Name → GenOptions → Array IR.Module → IO (Except UInt32 (Array (String × String)))
  /-- Links 2 to 4 of "proved end to end" (Leanto/EndToEnd.lean) for the
  functions named, from the IR `emit` reads and the plain IR program (the one
  `gen --validate` transcribes): `none` for a function they hold for, else the
  function at fault (it or one it calls) and why. `none` here: the language
  has no backend proof, and nothing is proved end to end. -/
  endToEnd : Option (Lean.Name → GenOptions → Array IR.Module → IR.Eval.Program → List Lean.Name →
    List (Lean.Name × Option (Lean.Name × String))) := none

end Leanto
