import Lean
import Leanto
import Leanto.Lang
import Leanto.Eval
import Leanto.Vectors
import Leanto.Vectors.Plan
import Leanto.Backend.TSVectors
import Leanto.Backend.PathCheck
import Leanto.Backend.TyVars
import Leanto.Scaffold
import Leanto.Contract
import Leanto.ExploreRecord
import Leanto.Transcribe
import Leanto.Validate
import Leanto.EndToEnd
import Leanto.Subset
import Leanto.E2eCache
import Leanto.IR.Typing

/-!
# The `leanto` command line

Every command, for the languages an executable was built with
(`Leanto.Lang`): `leanto` (Main.lean) has all six, `leanto-ts` (and the
others, Leanto/Exe/) one. Each executable's `main` is `Leanto.Cli.main`
with its languages.
-/

open Lean

namespace Leanto.Cli

def usage : String :=
  s!"usage: leanto [--root <dir>] <command>            <dir>: the host Lean project (default: .)
       leanto --version
       leanto list <Module>                       list declarations tagged @[leanto]
       leanto list --subset <Module>              and whether each is in the provable subset, or why
                                                  not (docs/provable-subset.md); reads the source only
       leanto dump-ir <Module>                    print Core IR as JSON
       leanto dump-ir --plain <Module>            the same, before the self tail call loop (Leanto/TailLoop.lean)
       leanto dump-ir --lean <Module>             each @[leanto] function as a Lean definition <f>_ir
                                                  from its plain IR, primitives as Lower/Prims.lean maps
                                                  them; refused functions say why (Leanto/Transcribe.lean)
       leanto validate <Module>                   the translation check of each exported function (`gen --validate`):
                                                  proved, or tested only and why (Leanto/Validate.lean)
       leanto gen <Module> --to ts|rb|py|java|go|rs --out <dir> [--runtime file|package] [--no-codecs] [--json api]
                                                  generate TypeScript, Ruby, Python, Java, Go or Rust into <dir>;
                                                  --runtime package imports the runtime installed from
                                                  {Leanto.Host.repository} at leanto's exact version
                                                  (docs/guide.md, \"Install the runtime\") instead of
                                                  writing it next to the code (the default, file);
                                                  --no-codecs skips the JSON codecs;
                                                  --json api adds the API JSON codecs
                                                  (<T>ApiCodec, docs/proposals/api-json.md), beside them;
                                                  --cost-lint=warn|error|off (default warn) sets the
                                                  cost lint's severity (Leanto/CostLint.lean):
                                                  warnings for accidentally superlinear Lean source,
                                                  errors (exit 1, nothing written) with =error
                                                  --validate: each exported function's doc comment says
                                                  whether its plain IR's transcription is proved equal to it,
                                                  or that it is proved end to end (TypeScript, Rust, Go)
                                                  --require-proved (implies --validate): refuse, writing
                                                  nothing, if an exported function is not proved end to end
                                                  (docs/end-to-end.md)
       leanto gen <Module> --to ts ... [--ts-imports ts|js|bare]
                                                  import specifiers ending in .ts (default), .js
                                                  (tsc emit, node16/nodenext) or bare (bundlers);
                                                  --ts-runtime is another name for --runtime
       leanto gen <Module> --to go ... [--module <path>] [--no-go-mod]
                                                  the generated module's path (default leanto.gen);
                                                  --no-go-mod writes no go.mod: the packages are
                                                  part of the host's module (--module <its path>/<dir>)
       leanto gen <Module> --to rs ... [--borrow-params]
                                                  emit read-only parameters by reference (&T, &str)
                                                  instead of by value (leanto's own ABI; the default)
       leanto gen <Module> --to rb ... [--rb-namespace <A::B>]
                                                  nest every generated module in A::B (needed
                                                  when a root module is named like Ruby's own)
       leanto batch <file>                        run the commands listed in <file>, one per line
                                                  (<stdout file>\\t<stderr file>\\t<command>), all
                                                  naming one module, imported and lowered once
       leanto explore <Module> [<model>] [--<bound> N]... [--depth D] [--max-states M] [--timeout S]
                      [--exact] [--no-symmetry] [--json] [query]
                                                  explore a model tagged @[leanto_explore] (Leanto.Explore):
                                                  check (default) | violates P | witness P | differ P Q
                                                  | scenario ACTION... | explore | list
       leanto explore <Module> <model> [--<bound> N]... --record <file>
                                                  run every property and write a record (bounds, states,
                                                  hash of the source); `leanto contract --records` lists
                                                  a model as explored within bounds only from a current one
       leanto explore --check <record|dir>...     fail on a record whose source or leanto version changed
       leanto gen <Module> --to java ... [--package <prefix>]
                                                  put every generated package under <prefix>
                                                  (com.acme.billing), the Lean library helpers and,
                                                  with --runtime file, the runtime included, so
                                                  that several generated libraries share a classpath
       leanto check <Module|Dir>...               every Spec.* has a proof without sorry or extra axioms
       leanto summary <Module|Dir>...             Markdown summary of the specs, for a PR description
                                                  (per function, not per module: leanto contract)
       leanto contract <Module> --proofs <Module|Dir>... [--md] [--records <File|Dir>...]
                      [--require-spec[=any|all]] [--check <contract.json>]
                                                  each public function's contract: the checks its
                                                  entry point runs, the specs that mention it (with
                                                  where: result, or only a hypothesis) and whether
                                                  each is proved, proved under assumptions, explored
                                                  within bounds or tested only; JSON, or Markdown with
                                                  --md. --require-spec fails when a function has no
                                                  proved spec (=any: tested-only counts); --check
                                                  fails when the JSON file is stale
       leanto gen <Module> --to <lang> --out <dir> --proofs <Module|Dir>... [--records <File|Dir>...]
                      [--require-spec[=any|all]] [--check]
                                                  print the contract in each public function's doc
                                                  comment (every language, one text); --check writes
                                                  nothing and fails when the blocks already in <dir>
                                                  differ from the ones generated now
       leanto replay <trace.json>... [--workflow <Name>] [--module <Module>]
                                                  run a trace a host recorded through the Lean
                                                  workflow; report the first step that differs
                                                  (exit 1), or that it agrees (exit 0)
       leanto eval <Module> <expr> [<file.json>|-]... [--timeout SECONDS]
                                                  print <expr>'s value as JSON (the generated codecs'
                                                  format), applied to arguments decoded from the
                                                  files (- is stdin): Lean's answers for host tests
       leanto vectors <Module> [--seed N] [--count N] [--out DIR] [--ts DIR] [--fn NAME]...
                      [--skip-refused [--allow-partial]] [--timeout SECONDS] [--check]
                                                  conformance vectors for the exported functions:
                                                  Lean's results on seeded random arguments, as JSON
                                                  lines in --out DIR (default `vectors`):
                                                  DIR/<Module>.jsonl; --ts DIR (the tree
                                                  `gen --to ts` wrote) also writes the TypeScript
                                                  replay test DIR/<Module>.test.ts into --out DIR,
                                                  beside the jsonl, importing from the --ts tree;
                                                  --timeout SECONDS kills the Lean program after
                                                  that long (default 120, 0: no limit);
                                                  --check compares a regeneration with the files
                                                  in --out DIR (proposals/vectors.md)
       leanto init [options]                      set up a Lean project for leanto in a host
                                                  repository (leanto init --help)"

initialize rootRef : IO.Ref (Option System.FilePath) ← IO.mkRef none

/-- Set by `leanto batch`: its jobs, which all name one module, share one
imported environment and one lowering per `traits`. -/
initialize batchRef : IO.Ref Bool ← IO.mkRef false
initialize envCache : IO.Ref (Option (Name × Environment)) ← IO.mkRef none
/-- The environment `contractsFor` imports (the module and its `--proofs`
modules), kept for the jobs of one batch: an imported environment is never
freed, so one import per `--proofs` job would add 1.6 GB each (the batch
process was killed, exit 137). Keyed by the module list it imported. -/
initialize proofsEnvCache : IO.Ref (Option (Array Name × Environment)) ← IO.mkRef none
initialize lowerCache : IO.Ref (Array ((Name × Bool × Bool × Bool) × Array Leanto.IR.Module × Array String)) ← IO.mkRef #[]

/-- The `@[leanto_cost_lint "<reason>"]` opt-outs of the module most
recently lowered by `lowerModule` (by function name, boxed copies
attributed to their source function by `Leanto.IR.CostLint`): `gen`
reads them for the cost lint. A batch process lowers one module, so
the cache hit path keeps the reasons of that module. -/
initialize costReasonsRef : IO.Ref (Std.HashMap Name String) ← IO.mkRef {}

/-- The trust level leanto imports with: 0, so any declaration leanto itself
adds to the environment is checked by the kernel. (Imported declarations are
never re-checked by `importModules`, at any trust level: `leanto check`
trusts the `.olean` files `lake build` wrote.) -/
def trustLevel : UInt32 := 0

/-- Set by `gen --validate` and `validate`: the environment also imports the
hint lemmas of Correctness/Validate/Hints.lean, when the search path has them
(a host project does not), and is kept for the second lowering. -/
initialize validateRef : IO.Ref Bool ← IO.mkRef false

/-- Import `mod` with environment extensions loaded: without `loadExts`, the
`@[leanto]` attribute, matcher info, instances and equation lemmas are missing. -/
def loadEnv (mod : Name) : IO Environment := do
  if let some (m, env) ← envCache.get then
    if m == mod then return env
  let (sysroot, sp) ← Leanto.Host.setup (← rootRef.get)
  initSearchPath sysroot sp
  let validate ← validateRef.get
  -- the hint module, if this search path has it (its `.olean`)
  let hints : Array Import ← if !validate then pure #[] else
    try
      if ← (← findOLean Leanto.Validate.hintModule).pathExists then
        pure #[{ module := Leanto.Validate.hintModule }]
      else pure #[]
    catch _ => pure #[]
  -- the denotation (Leanto/Denote.lean), part of leanto: `gen --validate`
  -- states each transcription's `FnOk` against it
  let den : Array Import := if validate then #[{ module := `Leanto.Denote }] else #[]
  let env ← importModules (#[{ module := mod }] ++ hints ++ den) {} (trustLevel := trustLevel) (loadExts := true)
  if (← batchRef.get) || validate then envCache.set (some (mod, env))
  return env

def runCore (env : Environment) (x : CoreM α) : IO α := do
  let (a, _) ← x.toIO { fileName := "<leanto>", fileMap := default } { env }
  return a

/-- Lower everything reachable from the `@[leanto]` decls of `mod`; print errors. -/
def lowerModule (mod : Name) (traits := false) (plain := false) (seqKinds := false) :
    IO (Option (Array Leanto.IR.Module)) := do
  let (mods, errors) ← match (← lowerCache.get).find? (·.1 == (mod, traits, plain, seqKinds)) with
    | some (_, r) => pure r
    | none => do
      let env ← loadEnv mod
      let (mods, errors) ← runCore env (Leanto.Lower.lowerAll traits plain seqKinds)
      -- the cost lint's opt-outs (`@[leanto_cost_lint "<reason>"]`), for `gen`
      let mut reasons : Std.HashMap Name String := {}
      for m in mods do
        for f in m.fns do
          if let some r := Leanto.costLintReason? env f.name then
            reasons := reasons.insert f.name r
      costReasonsRef.set reasons
      let r := (mods, errors.map (·.render))
      if ← batchRef.get then lowerCache.modify (·.push ((mod, traits, plain, seqKinds), r))
      pure r
  for e in errors do IO.eprintln e
  return if errors.isEmpty then some mods else none

def dumpIr (mod : Name) (plain : Bool := false) : IO UInt32 := do
  let some mods ← lowerModule mod (plain := plain) | return 1
  IO.println (Lean.toJson mods).pretty
  return 0

/-- The verdicts of `mod`'s exported functions, uncached (`validateModule`). -/
def validateModuleUncached (mod : Name) (seqKinds := false) (cache : Option String := none) :
    IO (Option (Array Leanto.Validate.Verdict × Array Leanto.IR.Module)) := do
  let some mods ← lowerModule mod (plain := true) (seqKinds := seqKinds) | return none
  let env ← loadEnv mod
  let tagged := Leanto.exportedDecls env
  -- every lowered function is transcribed (a helper is a callee of an
  -- exported one, proved first); only the exported ones get a verdict
  let fns := mods.foldl (init := #[]) fun acc m => acc ++ m.fns
  let types := mods.foldl (init := []) fun acc m => acc ++ m.types
  -- the measurement (`--e2e-count`) takes the verdicts of unchanged functions from its cache
  if let some dir := cache then
    if let some (vs, st) ← Leanto.E2eCache.cachedVerdicts dir env fns types (tagged.contains ·) then
      IO.eprintln s!"leanto: e2e cache {dir}: {st.hits} hit(s), {st.misses} miss(es) ({st.reproved} function(s) proved again; {st.msFingerprint} ms fingerprints, {st.msKeys} ms keys, {st.msProofs} ms proofs)"
      return some (vs, mods)
    IO.eprintln "leanto: e2e cache off: the validator's sources are not found; every verdict is proved"
  let vs ← Leanto.Validate.verdicts env fns types
  return some (vs.filter fun v => tagged.contains v.fn, mods)

initialize validateCache : IO.Ref (Array ((Name × Bool) × Array Leanto.Validate.Verdict × Array Leanto.IR.Module)) ←
  IO.mkRef #[]

/-- The verdicts of `mod`'s exported functions (`gen --validate`, `validate`):
their plain IR, transcribed and proved equal to the functions in the
environment (Leanto/Validate.lean), and the plain IR. `none` if the module does
not lower. In a batch (whose jobs name one module) the first is kept, so
`gen --validate` to two languages proves the transcriptions once. -/
def validateModule (mod : Name) (seqKinds := false) (cache : Option String := none) :
    IO (Option (Array Leanto.Validate.Verdict × Array Leanto.IR.Module)) := do
  if let some (_, vs, mods) := (← validateCache.get).find? (·.1 == (mod, seqKinds)) then
    return some (vs, mods)
  let r ← validateModuleUncached mod seqKinds cache
  if let some (vs, mods) := r then
    if ← batchRef.get then validateCache.modify (·.push ((mod, seqKinds), vs, mods))
  return r

/-- The provable subset's verdict on `fns` (Leanto/Subset.lean). -/
def subsetVerdicts (env : Environment) (fns : Array Name) : IO (Array (Name × Leanto.Subset.Verdict)) :=
  runCore env (Leanto.Subset.verdicts fns).run'

/-- The verdicts by name, for the functions `gen` and `validate` report on. -/
def subsetOf (mod : Name) (fns : Array Name) : IO (Std.HashMap Name Leanto.Subset.Verdict) := do
  let vs ← subsetVerdicts (← loadEnv mod) fns
  return vs.foldl (fun m (f, v) => m.insert f v) {}

/-- The line `gen --validate` prints after its summary: how the exported
functions not proved end to end split between those outside the provable
subset (by root cause) and those in it, not proved yet (by first failing
link). Labels and `--require-proved` do not read it. -/
def subsetSplit (langName : String) (gaps : Array (Name × Option Leanto.EndToEnd.Gap))
    (sub : Std.HashMap Name Leanto.Subset.Verdict) : String :=
  let bad := gaps.filterMap fun (f, g) => g.map (f, ·)
  let isOut (f : Name) : Bool := ((sub[f]?).map (!·.isIn)).getD false
  let outs := bad.filter (isOut ·.1)
  let ins := bad.filter (!isOut ·.1)
  let count (ks : Array String) : String :=
    ", ".intercalate (ks.toList.eraseDups.map fun k => s!"{(ks.filter (· == k)).size} {k}")
  let outKinds := outs.map fun (f, _) => ((sub[f]?).map (·.kind)).getD ""
  let inLinks := ins.map (·.2.link)
  s!"leanto: of the {bad.size} not proved end to end ({langName}): {outs.size} outside the provable subset" ++
    (if outs.isEmpty then "" else s!" ({count outKinds})") ++
    s!", {ins.size} in the subset, not proved yet" ++
    (if ins.isEmpty then "" else s!" ({count inLinks})") ++ " (docs/provable-subset.md)"

/-- What `--require-proved` and `validate` say of one function not proved:
`outside the provable subset: <reason>` or `in the subset, not proved yet`. -/
def subsetClause (sub : Std.HashMap Name Leanto.Subset.Verdict) (f : Name) : String :=
  match sub[f]? with
  | some v => if v.isIn then "in the subset, not proved yet" else s!"outside the provable subset: {v.reason}"
  | none => "in the subset, not proved yet"

/-- `--require-proved`'s reason for one function: its first failing link as
before (tests and tools match on that text), then `; in the subset, not proved
yet` or `; outside the provable subset: <reason>`. -/
def requiredWhy (sub : Std.HashMap Name Leanto.Subset.Verdict) (f : Name) (gap : String) : String :=
  s!"{gap}; {subsetClause sub f}"

/-- `leanto list --subset <Module>`: each `@[leanto]` declaration, `in` or
`out: <reason>` (docs/provable-subset.md). Reads the environment only: no
lowering, no proof. -/
def listSubset (mod : Name) : IO UInt32 := do
  let env ← loadEnv mod
  let vs ← subsetVerdicts env (Leanto.exportedDecls env)
  let isType (f : Name) : Bool := env.find? f matches some (.inductInfo _)
  for (f, v) in vs do
    let what := if isType f then s!"{f} (type)" else toString f
    IO.println (if v.isIn then s!"{what} in" else s!"{what} out: {v.reason}")
  -- the counts are of functions; tagged types are listed, not counted
  let fns := vs.filter fun (f, _) => !isType f
  let outs := fns.filter (!·.2.isIn)
  let notYet := outs.filter fun (_, v) => match v with | .out _ _ c _ => c.notYet | _ => false
  IO.println s!"{fns.size - outs.size} of {fns.size} exported functions in the provable subset; {outs.size - notYet.size} out by design, {notYet.size} not supported yet"
  IO.println "note: `in` reads the source only; it does not check that gen translates the function. A construct lowering refuses is reported, with its location, by `lake build` (the @[leanto] check) and by `leanto gen` or `leanto dump-ir`"
  return 0

/-- `leanto typecheck [--verbose] <Module>`: whether each exported function of
the module's plain IR is well typed (Leanto/IR/Typing.lean), it and every
function it can call; `--verbose` prints the reason for each that is not. -/
def typecheckCmd (mod : Name) (verbose : Bool) (seqKinds := false) : IO UInt32 := do
  let some mods ← lowerModule mod (plain := true) (seqKinds := seqKinds) | return 1
  let E := Leanto.IR.Typing.Env.ofModules mods
  let p := Leanto.IR.Eval.Program.ofModules mods
  let own : Std.HashMap Name (Option String) := E.fns.fold (init := {}) fun acc n f =>
    acc.insert n (match Leanto.IR.Typing.checkFn E f with | .ok () => none | .error e => some e)
  let exported := mods.foldl (fun acc m => acc ++ (m.fns.filter (·.exported)).toArray) #[]
  let mut ok := 0
  for f in exported do
    if Leanto.EndToEnd.typeOk p E f.name then
      ok := ok + 1; IO.println s!"{f.name} well typed"
    else
      -- the reason: the first function the call reaches that fails on its own
      let why := (Leanto.EndToEnd.reach p f.name).findSome? fun g =>
        match own[g]? with
        | some (some why) => some (if g == f.name then why else s!"{g}: {why}")
        | some none => none
        | none => some s!"{g}: not in the program"
      IO.println s!"{f.name} not well typed{if verbose then s!": {why.getD "a call it reaches does not check against the functions the call reaches"}" else ""}"
  IO.println s!"{ok} of {exported.size} exported functions well typed"
  return 0

/-- `leanto validate [--verbose] <Module>`: one line per exported function, its
verdict; `--verbose` adds the first error of each failed proof. -/
def validateCmd (mod : Name) (verbose : Bool) : IO UInt32 := do
  validateRef.set true
  let some (vs, _) ← validateModule mod | return 1
  let sub ← subsetOf mod ((vs.filter (!·.proved)).map (·.fn))
  for v in vs do
    IO.println s!"{v.fn} {if v.proved then "proved" else s!"tested only: {v.why}"}"
    if !v.proved then IO.println s!"  {subsetClause sub v.fn}"
    if verbose && !v.detail.isEmpty then IO.println s!"  {v.detail}"
    -- a proved function whose f_ir is not shown to be its IR's denotation
    -- keeps the transcription hypothesis (Leanto/Denote.lean)
    if verbose && v.proved && !v.denoted then IO.println s!"  not its IR's denotation: {v.denWhy}"
  let unproved := vs.filter (!·.proved)
  let outN := (unproved.filter fun v => ((sub[v.fn]?).map (!·.isIn)).getD false).size
  IO.println s!"{vs.filter (·.proved) |>.size} of {vs.size} exported functions proved"
  IO.println s!"of the {unproved.size} not proved: {outN} outside the provable subset, {unproved.size - outN} in the subset, not proved yet (docs/provable-subset.md)"
  IO.println s!"{vs.filter (fun v => v.proved && v.denoted) |>.size} of {vs.size} proved with f_ir its IR's denotation (no transcription hypothesis)"
  return 0

/-- `leanto dump-ir --lean <Module>` (proofs-0.8 M0): the typed transcription of
the module's lowered functions (its `@[leanto]` ones and their helpers), from their plain IR
(Leanto/Transcribe.lean). -/
def dumpLean (mod : Name) : IO UInt32 := do
  -- one import: batch mode keeps the environment for the second `loadEnv`
  batchRef.set true
  let some mods ← lowerModule mod (plain := true) | return 1
  let env ← loadEnv mod
  -- every lowered function, as `validateModule` does: a helper is a callee
  let fns := mods.foldl (init := #[]) fun acc m => acc ++ m.fns
  IO.print (← runCore env (Leanto.Transcribe.transcribeModule mod fns))
  return 0

/-! ## Writing into `--out`

`--out` may hold anything (it is often a directory in the user's repository,
which a pull request can fill with symlinks), so leanto writes and removes
only regular files reached through real directories inside it: never through a
symlink, never a directory, never a path that leaves it. -/

/-- The name of the file in `--out` that lists what the last run wrote. -/
def manifestName : String := ".leanto-files"

/-- A plain relative path: components separated by `/`, none empty, `.` or
`..`, and no `\\` or `:` (Windows separators and drive letters), so it
cannot leave the directory it is joined to. -/
def safeRelative (p : String) : Bool :=
  !p.isEmpty && (p.splitOn "/").all fun c =>
    !c.isEmpty && c != "." && c != ".." && !c.any (fun ch => ch == '\\' || ch == ':' || ch == '\x00')

/-- The type of the entry at `p` itself (a symlink is `.symlink`, not what it
points to), or `none` if there is none. -/
def entryType? (p : System.FilePath) : IO (Option IO.FS.FileType) := do
  try return some (← p.symlinkMetadata).type
  catch | .noFileOrDirectory .. => return none
        | e => throw e

/-- `out / rel` if every directory between them is a real directory (not a
symlink): missing ones are created with `create`, else give `none`. Throws if
`rel` is not `safeRelative` or a directory on the way is not a directory. -/
def underOut (out : System.FilePath) (rel : String) (create : Bool) :
    IO (Option System.FilePath) := do
  unless safeRelative rel do
    throw <| IO.userError s!"{rel}: not a plain relative path inside {out}"
  let mut dir := out
  for part in (rel.splitOn "/").dropLast do
    dir := dir / part
    match ← entryType? dir with
    | some .dir => pure ()
    | none => if create then IO.FS.createDir dir else return none
    | some _ => throw <| IO.userError <|
        s!"{dir}: not a directory (a symlink or a file): leanto writes only inside {out}"
  return some (out / rel)

/-- A fresh temporary staging directory under `out` (never an existing
entry: `out` may be a user's directory). -/
partial def freshStageDir (out : System.FilePath) (pid : UInt32) (k : Nat := 0) :
    IO System.FilePath := do
  if k > 100 then throw <| IO.userError s!"{out}: could not create a staging directory"
  let d := out / s!".leanto-stage-{pid}-{k}"
  match ← entryType? d with
  | none =>
    try
      IO.FS.createDir d
      return d
    catch _ => freshStageDir out pid (k + 1)
  | some _ => freshStageDir out pid (k + 1)

/-- Write `files` into `out`, then the manifest. `.leanto-files` in `out` lists
what the previous run wrote: files it lists that this run does not write
are stale and removed. Files leanto did not write are never touched: a file
already at a path this run writes, that the manifest does not list and that
differs from what would be written, stops the run (every such path is named)
before anything is removed or written; so does a path that is not a regular
file. Nothing the manifest names that is not a regular file inside `out` is
removed (the manifest is a file in the user's tree, so it is not trusted).

Every new file is written into a staging directory under `out` first; only
when all of them (and the manifest) are written are they renamed over their
targets, and stale files are removed last. A failure while writing therefore
leaves `out` untouched (no stale file removed, no target half-written), and a
rename failure leaves every target it did replace complete and the old
manifest in place, which a rerun repairs. -/
def writeOut (out : System.FilePath) (files : Array (String × String)) : IO Unit := do
  let paths := files.map (·.1)
  IO.FS.createDirAll out
  let manifest := out / manifestName
  let old ← match ← entryType? manifest with
    | none => pure #[]
    | some .file => IO.FS.lines manifest
    | some _ => throw <| IO.userError s!"{manifest}: not a regular file (a symlink or a directory)"
  -- Every target is checked before anything changes, so a refusal leaves `out`
  -- as it was (no stale file removed, no file half-written).
  let mut foreign : Array String := #[]
  for (path, contents) in files do
    let some file ← underOut out path (create := false) | continue
    match ← entryType? file with
    | none => pure ()
    | some .file =>
      if !old.contains path then
        if (← IO.FS.readBinFile file) != contents.toUTF8 then foreign := foreign.push file.toString
    | some _ => throw <| IO.userError <|
        s!"{file}: not a regular file (a symlink or a directory): leanto writes only inside {out}"
  unless foreign.isEmpty do
    throw <| IO.userError <| s!"{out}: nothing written: leanto would overwrite " ++
      s!"{foreign.size} file(s) it did not write ({manifestName} does not list them):\n  " ++
      "\n  ".intercalate foreign.toList ++
      "\nMove them out of the way (or delete them, if they are old generated files) and rerun."
  let stage ← freshStageDir out (← IO.Process.getPID)
  try
    -- Stage every file (and the manifest) before touching any target.
    let mut staged : Array (String × System.FilePath) := #[]
    for (path, contents) in files do
      let dst := stage / path
      if let some d := dst.parent then IO.FS.createDirAll d
      IO.FS.writeFile dst contents
      staged := staged.push (path, dst)
    let stagedManifest := stage / manifestName
    IO.FS.writeFile stagedManifest <| String.join <|
      (paths.qsort (· < ·)).toList.map (· ++ "\n")
    -- Replace targets with whole files, then remove stale files (last).
    for (path, src) in staged do
      let some file ← underOut out path (create := true) | unreachable!
      match ← entryType? file with
      | none | some .file => IO.FS.rename src file
      | some _ => throw <| IO.userError <|
          s!"{file}: not a regular file (a symlink or a directory): leanto writes only inside {out}"
      IO.println s!"wrote {file}"
    for p in old do
      if p.isEmpty || paths.contains p then continue
      try
        let some file ← underOut out p (create := false) | continue
        match ← entryType? file with
        | none => pure ()
        | some .file =>
          IO.FS.removeFile file
          IO.println s!"removed {file}"
        | some _ => throw <| IO.userError s!"{file}: not a regular file (a symlink or a directory)"
      catch e => IO.eprintln s!"leanto: not removed: {e}"
    match ← entryType? manifest with
    | none | some .file => IO.FS.rename stagedManifest manifest
    | some _ => throw <| IO.userError s!"{manifest}: not a regular file (a symlink or a directory)"
    IO.FS.removeDirAll stage
  catch e =>
    (try IO.FS.removeDirAll stage catch _ => pure ())
    throw e

/-- A `check`/`summary` argument as a module name: `Specs`, `Specs.Money`,
and the path forms `Specs/`, `./Specs/Money.lean` all work. `none` if it is
not one (empty, or a component that is empty, `.` or `..`). -/
def moduleArg? (arg : String) : Option String := Id.run do
  let mut a := arg
  while a.startsWith "./" do a := (a.drop 2).toString
  while a.endsWith "/" do a := (a.dropEnd 1).toString
  if a.endsWith ".lean" then a := (a.dropEnd 5).toString
  let parts := a.splitOn "/" |>.flatMap (·.splitOn ".")
  if parts.any (·.isEmpty) then return none
  return some (".".intercalate parts)

/-- `Specs` names the module `Specs.lean` if it exists, plus every module in
the directory `Specs/`. -/
partial def expandModule (root : System.FilePath) (arg : String) : IO (Array Name) := do
  let some m := moduleArg? arg
    | throw <| IO.userError s!"{arg}: not a module name (Specs.Money) or a path to one (Specs/Money.lean)"
  let base : System.FilePath := root / (m.replace "." "/")
  let pre := base.toString ++ "/"
  let mut mods := #[]
  if ← (base.addExtension "lean").pathExists then mods := mods.push m.toName
  if ← base.isDir then
    let files ← base.walkDir
    for f in files.qsort (·.toString < ·.toString) do
      let rel := (f.withExtension "").toString
      if f.extension == some "lean" && rel.startsWith pre then
        mods := mods.push (m ++ "." ++ (rel.drop pre.length).toString.replace "/" ".").toName
  -- a module name that is no file under the root but is built (a batch runs in
  -- the dev package, whose root holds none of the sources): the module itself
  if mods.isEmpty && !(← base.isDir) then
    try
      if ← (← findOLean m.toName).pathExists then return #[m.toName]
    catch _ => pure ()
  -- an existing directory with no modules (proposals/ with none open) is empty
  if mods.isEmpty && !(← base.isDir) then throw <| IO.userError s!"no module or directory {arg} in {root}"
  return mods

/-! ## Contracted exports: `leanto contract`, `gen --proofs` (Leanto/Contract.lean) -/

/-- The contracts of the public functions of `mods` (what `mod` lowered
to): the specs of `o.proofs` that mention each, with their proofs checked as
`leanto check` does. `.error` (exit code 1, the problems printed) when a
listed spec has no proof, a `sorry` or a non-standard axiom. -/
unsafe def contractsFor (mod : Name) (mods : Array Leanto.IR.Module) (o : GenOptions) :
    IO (Except UInt32 (Array Leanto.Contract.FnContract)) := do
  let root? ← rootRef.get
  let (sysroot, sp) ← Leanto.Host.setup root?
  initSearchPath sysroot sp
  let proofMods ← o.proofs.toArray.flatMapM (expandModule (root?.getD "."))
  -- exploration records (M2): only a record whose source hash matches the
  -- current source counts; a stale one is reported and ignored
  let recs ← Leanto.ExploreRecord.load (root?.getD ".") o.explored
  Leanto.ExploreRecord.report recs
  -- (importing clears it again, so a second import in one process needs it set)
  enableInitializersExecution
  let want := #[mod] ++ proofMods ++ Leanto.ExploreRecord.modules recs.fresh
  let env ← match ← proofsEnvCache.get with
    | some (ms, env) => if ms == want then pure env else
        importModules (want.map ({ module := · })) {} (trustLevel := trustLevel) (loadExts := true)
    | none => do
        let env ← importModules (want.map ({ module := · })) {} (trustLevel := trustLevel) (loadExts := true)
        if ← batchRef.get then proofsEnvCache.set (some (want, env))
        pure env
  let fns : Std.HashSet Name := mods.foldl (init := {}) fun s m =>
    m.fns.foldl (fun s f => if f.exported then s.insert f.name else s) s
  let (a, refined) ← runCore env do
    let r ← Leanto.Specs.check proofMods.contains proofMods.contains
    let a ← Leanto.Contract.analyze r fns proofMods.contains
    let refined ← (Leanto.Contract.refinedParams fns.toArray).run'
    pure (a, refined)
  -- warnings (Leanto.Vacuous): a proved spec that says nothing; never a failure
  for w in a.warnings do IO.eprintln w
  unless a.problems.isEmpty do
    for p in a.problems do IO.eprintln p
    return .error 1
  -- extension point (M2, M3): explorations that name a function, and the
  -- assumption kits a spec's statement uses, join `refs` and `explored` here
  let (exps, notes) := Leanto.ExploreRecord.explored env fns recs.fresh
  for n in notes do IO.eprintln n
  return .ok (Leanto.Contract.build mods a.refs refined (explored := Leanto.ExploreRecord.byFunction exps))

/-- `--require-spec`: the public functions that do not meet the gate, as an
error text, or `none`. `=all` also names each spec of such a function that is
not a proof (tested only, proved under assumptions, or vacuous). -/
def requireSpecError (cs : Array Leanto.Contract.FnContract) (o : GenOptions) : Option String :=
  o.requireSpec.bind fun gate =>
    let bad := Leanto.Contract.lacking cs gate
    if bad.isEmpty then none else
      let src (c : Leanto.Contract.FnContract) := if c.source.isEmpty then "" else s!" ({c.source})"
      match gate with
      | .all =>
        some <| s!"error: --require-spec=all: {bad.size} public function(s) not meeting it (every spec proved):\n" ++
          String.join (bad.toList.map fun c =>
            s!"  {c.fn}{src c}: {c.statusLabel}\n" ++
            String.join ((c.specs.filter (!·.isProof)).toList.map fun s =>
              s!"    {s.name} ({s.file}{if s.line == 0 then "" else s!":{s.line}"}): {s.statusText}\n"))
      | _ =>
        let any := gate == .any
        let need := if any then "a spec (proved, or tested only)" else "a proved spec"
        some <| s!"error: --require-spec{if any then "=any" else ""}: {bad.size} public function(s) without {need}:\n" ++
          String.join (bad.toList.map fun c => s!"  {c.fn}{src c}: {c.statusLabel}\n")

/-- `gen --check`: the contract blocks of the generated `files` against the
ones already in `out`. Prints each stale block's first differing line. A
committed file whose blocks would no longer be generated (the file is still
written without them, or is no longer written: `.leanto-files` lists it) is
stale too: its blocks claim what the code no longer says. -/
def checkBlocksIn (out : System.FilePath) (files : Array (String × String)) : IO UInt32 := do
  let mut stale := 0
  let mut blocks := 0
  let committedText (path : String) : IO String := do
    let some file ← underOut out path (create := false) | return ""
    match ← entryType? file with
      | some .file => IO.FS.readFile file
      | _ => pure ""
  for (path, text) in files do
    let fresh := Leanto.Backend.Common.contractBlocks text
    if fresh.isEmpty then
      let old := Leanto.Backend.Common.contractBlocks (← committedText path)
      unless old.isEmpty do
        stale := stale + 1
        IO.eprintln s!"{out / path}: stale contract block(s): {old.length} committed, none generated now"
      continue
    blocks := blocks + fresh.length
    let some file ← underOut out path (create := false)
      | IO.eprintln s!"{out / path}: missing (generate it)"; stale := stale + 1; continue
    let committed ← match ← entryType? file with
      | some .file => IO.FS.readFile file
      | _ => pure ""
    let old := Leanto.Backend.Common.contractBlocks committed
    if old == fresh then continue
    stale := stale + 1
    IO.eprintln s!"{file}: stale contract block(s): {old.length} committed, {fresh.length} generated now"
    for (o, n) in (old.zip fresh) do
      if o != n then
        let pair := (o.zip n).find? fun (a, b) => a != b
        match pair with
        | some (a, b) => IO.eprintln s!"  committed: {a}\n  generated: {b}"
        | none => IO.eprintln s!"  committed {o.length} lines, generated {n.length}"
        break
  -- files the last run wrote (the manifest) that this one would not
  let manifest := out / manifestName
  if let some .file ← entryType? manifest then
    let paths := files.map (·.1)
    for p in ← IO.FS.lines manifest do
      if p.isEmpty || paths.contains p then continue
      let old := Leanto.Backend.Common.contractBlocks (← try committedText p catch _ => pure "")
      unless old.isEmpty do
        stale := stale + 1
        IO.eprintln s!"{out / p}: no longer generated, but has {old.length} contract block(s)"
  if blocks == 0 && stale == 0 then
    IO.eprintln "leanto: --check: nothing to check (no contract block would be generated)"
    return 1
  if stale == 0 then IO.println s!"contract blocks up to date ({blocks})"
  return if stale == 0 then 0 else 1

/-- `--check` with `--records`: a stale record (its source or leanto changed
since it ran) is an error, reported before anything else; true if there is one. -/
def staleRecords (o : GenOptions) : IO Bool := do
  -- the search path: a record is current only if the build is of its sources
  let (sysroot, sp) ← Leanto.Host.setup (← rootRef.get)
  initSearchPath sysroot sp
  let l ← Leanto.ExploreRecord.load ((← rootRef.get).getD ".") o.explored
  Leanto.ExploreRecord.report l
  return !l.stale.isEmpty

/-- Proved end to end (Leanto/EndToEnd.lean): each exported function of `mods`
(the IR `emit` reads) and the first link of the chain that fails for it, if
one does. Link 1 is `--validate`'s verdict (`verdicts`, with the plain IR it
transcribed); links 2 to 4 are the language's (`Lang.endToEnd`). A function
the language's check rejects because of a function a pass changed (its
declaration differs from the plain one) is put in the `passes` bucket, named
by the first pass (`stages`) after which it differs. -/
def endToEndGaps (lang : Lang) (mod : Name) (o : GenOptions) (mods : Array Leanto.IR.Module)
    (stages : Array (String × Array Leanto.IR.Module))
    (verdicts : Option (Array Leanto.Validate.Verdict × Array Leanto.IR.Module)) :
    IO (Array (Name × Option Leanto.EndToEnd.Gap)) := do
  let exported := mods.foldl (fun acc m => acc ++ ((m.fns.filter (·.exported)).map (·.name)).toArray) #[]
  let some e2e := lang.endToEnd
    | return exported.map fun f => (f, some (Leanto.EndToEnd.noBackendProof lang.name))
  let some (vs, plainMods) := verdicts
    | return exported.map fun f =>
        (f, some { link := "transcription", why := "not validated (gen --validate proves it)" })
  let proved : Std.HashMap Name Leanto.Validate.Verdict := vs.foldl (fun m v => m.insert v.fn v) {}
  let plain := Leanto.IR.Eval.Program.ofModules plainMods
  let rest := e2e mod o mods plain exported.toList
  let restOf : Std.HashMap Name (Option (Name × String)) := rest.foldl (fun m (f, g) => m.insert f g) {}
  -- what the evaluator reads of a declaration, as text, to compare two of them
  let key (f : Leanto.IR.FnDecl) : String :=
    (Lean.Json.arr #[Lean.toJson (f.params.map (·.1)), Lean.Json.arr (f.params.map (Lean.toJson ·.2)).toArray,
      Lean.toJson f.ret, Lean.Json.arr (f.body.map Leanto.IR.Stmt.toJson).toArray]).compress
  let declIn (ms : Array Leanto.IR.Module) (g : Name) : Option Leanto.IR.FnDecl :=
    ms.findSome? fun m => m.fns.find? (·.name == g)
  return exported.map fun f =>
    match proved[f]? with
    | none => (f, some { link := "transcription", why := "not validated" })
    | some v =>
      if !v.proved then (f, some { link := "transcription", why := v.why }) else
      match restOf[f]? with
      | some none =>
        -- the transcription hypothesis is discharged only for a denoted
        -- function (Correctness/EndToEnd/Transcription.lean): any other keeps
        -- it, so it is proved end to end only under the hypothesis
        if v.denoted then (f, none)
        else (f, some { link := Leanto.EndToEnd.hypothesisLink, why := s!"f_ir is not shown to be its IR's denotation: {v.denWhy}" })
      | none => (f, some { link := "target", why := "not checked" })
      | some (some (g, why)) =>
        let p := (plain.fns[g]?).map key
        let changed := stages.toList.find? fun (_, ms) => (declIn ms g).map key != p
        match p, changed with
        | some _, some (pass, _) =>
          (f, some { link := "passes", why := s!"{pass} changed {g}" })
        | _, _ =>
          let link := if why.startsWith "primitive" then "runtime" else "target"
          (f, some { link, why := if g == f then why else s!"{g}: {why}" })

unsafe def gen (lang : Lang) (mod : Name) (out : System.FilePath) (o : GenOptions) : IO UInt32 := do
  if let some code ← lang.prepare o then return code
  if o.proofs.isEmpty && (o.requireSpec.isSome || o.checkBlocks || !o.explored.isEmpty) then
    IO.eprintln "leanto: --require-spec, --records and --check need --proofs <spec and proof modules>"
    return 2
  if o.checkBlocks && !o.explored.isEmpty then
    if ← staleRecords o then return 1
  let tsCodecs := !o.noCodecs
  let langCode := lang.code
  -- Rust's types implement `PartialEq`, `Ord`, `Hash` and `Default` by
  -- calling the hand-written Lean instances they follow (audit/rs R8)
  if o.validate then validateRef.set true
  -- TypeScript, Ruby and Python keep the conversions between lists and arrays
  -- (`seqKinds`, Lower/Basic.lean)
  let seqKinds := ["ts", "rb", "py"].contains langCode
  let tStart ← IO.monoMsNow
  let some mods ← lowerModule mod (traits := langCode == "rs") (seqKinds := seqKinds) | return 1
  let tLowered ← IO.monoMsNow
  -- `--validate`: each exported function's translation label (Leanto/Validate.lean),
  -- in its doc comment; without it nothing changes
  let loweredMods := mods
  let (mods, verdicts) ← if !o.validate then pure (mods, none) else
    match ← validateModule mod (seqKinds := seqKinds) (cache := o.e2eCount) with
    | none => return 1
    | some (vs, plain) =>
      IO.eprintln s!"leanto: {mod}: {vs.filter (·.proved) |>.size} of {vs.size} exported functions proved; {vs.filter (!·.proved) |>.size} tested only"
      pure (Leanto.Validate.attach mods vs, some (vs, plain))
  let tVal ← IO.monoMsNow
  -- `--proofs`: each public function's contract, printed in its doc comment
  -- by every backend (one renderer: Backend/Common.lean). Without it
  -- nothing changes.
  let mods ← if o.proofs.isEmpty then pure mods else
    match ← contractsFor mod mods o with
    | .error code => return code
    | .ok cs =>
      if let some e := requireSpecError cs o then IO.eprintln e; return 1
      pure (Leanto.Contract.attach mods cs)
  -- the lowered IR, for the cost lint (below); the passes after this
  -- point shadow `mods`, and the lint never writes through it
  let lintMods := mods
  -- a type parameter no field uses is an error in Rust and in strict
  -- TypeScript; it carries nothing at run time, so no language gets it
  -- two modules whose names differ only in case or underscores would get one
  -- file (Leanto/Backend/PathCheck.lean): reject before writing anything
  if let some e := Leanto.Backend.Paths.moduleClashBy lang.name lang.moduleFile (mods.map (·.name)) then
    IO.eprintln s!"error: {e}"; return 1
  let mods := Leanto.IR.dropUnusedTypeParams mods
  let mut stages : Array (String × Array Leanto.IR.Module) := #[("lowering (Leanto/TailLoop.lean, loops)", loweredMods), ("dropUnusedTypeParams", mods)]
  -- a codec that could not check what Lean's types promise is not written
  -- (docs/limitations.md, "JSON codecs")
  if tsCodecs then
    let errs := Leanto.IR.codecErrors mods
    unless errs.isEmpty do
      for e in errs do IO.eprintln e.render
      return 1
  -- type parameters that print like each other or like a type they see
  -- (`{a A}`; `t` beside a structure `T`) are renamed for every language
  let mods := Leanto.Backend.TyVars.renameTyVars mods
  stages := stages.push ("renameTyVars", mods)
  -- Java, Go and Rust options nest natively, and TypeScript's, Ruby's and Python's are
  -- tagged at every type (runtime.ts, runtime/py, "Lists and options"): no boxed `Option`s
  -- (IR.lean)
  let mods := if ["ts", "rb", "java", "go", "rs", "py"].contains langCode then Leanto.IR.eraseOptionBoxes mods else mods
  stages := stages.push ("eraseOptionBoxes", mods)
  -- TypeScript's, Ruby's and Python's lists are linked: a loop walks one by the list
  -- itself, not by an index (Leanto/IR/ListCursors.lean)
  let mods := if seqKinds then Leanto.IR.ListCursors.run mods else mods
  stages := stages.push ("ListCursors (Leanto/IR/ListCursors.lean)", mods)
  let mods := if langCode == "rs" then Leanto.IR.dropUnitLets (Leanto.IR.dropEmptyMatches mods) else mods
  stages := stages.push ("dropUnitLets", mods)
  -- tail recursion `Lower` kept because a closure captures a parameter: a
  -- loop in Rust, whose closures capture clones (Leanto/TailLoop.lean)
  let mods := if langCode == "rs" then Leanto.IR.tailLoops mods else mods
  stages := stages.push ("tailLoops (Leanto/TailLoop.lean)", mods)
  -- arrays nothing else holds, in variables, structure fields and across
  -- calls, are updated in place (Leanto/Own.lean); lists built by `::` and
  -- strings too (Leanto/InPlace.lean). Rust counts references itself,
  -- JavaScript's strings are ropes. Python's owned arrays are lists, frozen
  -- to tuples where ownership ends (Leanto/Own.lean, "Python"). Every
  -- language but Rust (whose by-value arguments are consumed already) also
  -- exports a consuming entry point (`stepConsume`, `StepConsume`,
  -- `step_consume`) for a state machine the host drives (Leanto/Own.lean, "The boundary with host code")
  let mods := if ["ts", "rb", "java", "go"].contains langCode then Leanto.IR.Own.run mods (sharedConsts := langCode == "rb") (hostConsume := true)
    else if langCode == "py" then Leanto.IR.Own.run mods (freeze := true) (hostConsume := true) (lists := false)
    else mods
  stages := stages.push ("Own (Leanto/Own.lean)", mods)
  -- (not TypeScript, whose lists are the IR's cons cells: `::` is O(1) already, and a
  -- builder would make a list an array)
  -- (Ruby's and Python's lists are cons cells too: only their strings)
  let mods := if langCode == "rs" || langCode == "ts" then mods else Leanto.IR.InPlace.inPlace
    { strings := true, lists := langCode != "rb" && langCode != "py" } mods
  stages := stages.push ("InPlace (Leanto/InPlace.lean)", mods)
  -- proved end to end (Leanto/EndToEnd.lean): each exported function's verdict,
  -- its label (with --validate), the summary line, and --require-proved
  let tPasses ← IO.monoMsNow
  let gaps ← endToEndGaps lang mod o mods stages verdicts
  IO.eprintln (Leanto.EndToEnd.summary lang.name gaps)
  -- `LEANTO_E2E_PROFILE=<file>`: where this job's time went, in ms, one
  -- `<lang>\t<module>\t<phase>\t<ms>` line each (tests/e2e/coverage.sh --profile)
  if let some path := (← IO.getEnv "LEANTO_E2E_PROFILE") then
    let h ← IO.FS.Handle.mk path .append
    let tEnd ← IO.monoMsNow
    for (ph, ms) in [("lowering", tLowered - tStart), ("validation", tVal - tLowered),
        ("passes", tPasses - tVal), ("target-checks", tEnd - tPasses)] do
      h.putStrLn s!"{langCode}\t{mod}\t{ph}\t{ms}"
  -- the provable subset (Leanto/Subset.lean): with --validate, which of the
  -- functions not proved are outside it, and which are leanto's gaps
  let sub ← if !o.validate then pure {} else
    subsetOf mod ((gaps.filter (·.2.isSome)).map (·.1))
  if o.validate && gaps.any (·.2.isSome) then IO.eprintln (subsetSplit lang.name gaps sub)
  -- `LEANTO_E2E_LOG=<file>`: append each exported function's verdict,
  -- `<lang>\t<function>\tproved` or `<lang>\t<function>\t<link>\t<why>`
  -- (tests/e2e/coverage.sh); no effect on the output
  if let some path := (← IO.getEnv "LEANTO_E2E_LOG") then
    let h ← IO.FS.Handle.mk path .append
    for (f, g) in gaps do
      h.putStrLn <| match g with
        | none => s!"{langCode}\t{f}\tproved"
        | some g => s!"{langCode}\t{f}\t{g.link}\t{g.why}"
  -- the measurement writes nothing else (`GenOptions.e2eCount`)
  if o.e2eCount.isSome then return 0
  if o.requireProved then
    let bad := gaps.filter (·.2.isSome)
    unless bad.isEmpty do
      let fns := mods.foldl (fun m md => md.fns.foldl (fun m f => m.insert f.name f) m) ({} : Std.HashMap Name Leanto.IR.FnDecl)
      for (f, g) in bad do
        let loc := match fns[f]?.bind (·.source) with
          | some l => s!"{l.file}:{l.line}:{l.col}: "
          | none => ""
        IO.eprintln s!"{loc}error: --require-proved: {f} is not proved end to end ({lang.name}): {requiredWhy sub f ((g.map Leanto.EndToEnd.Gap.render).getD "")}"
      IO.eprintln s!"leanto: --require-proved: {bad.size} exported function(s) not proved end to end ({lang.name}); nothing written"
      return 1
  let mods := if !o.validate then mods else
    Leanto.EndToEnd.attach (Leanto.EndToEnd.labelLang langCode lang.name) mods gaps
  -- the cost lint (Leanto/CostLint.lean): read-only over the IR, so it
  -- never changes generated code. The append/index/scan/exponential
  -- patterns run over the lowered IR (`lintMods`); the `copy` pattern
  -- runs over the IR above, after the ownership passes, where a
  -- remaining copying primitive in a loop means uniqueness was not
  -- proved (Rust counts references itself, so it has no `copy` hits).
  unless o.costLint == "off" do
    let reasons ← costReasonsRef.get
    let mut hits := Leanto.IR.CostLint.lint reasons lintMods
    unless langCode == "rs" do
      let origFns : Std.HashSet Name :=
        lintMods.foldl (init := {}) fun a m =>
          m.fns.foldl (fun a f => a.insert f.name) a
      for h in Leanto.IR.CostLint.lintCopy reasons mods do
        if !(hits.any fun h' => h'.name == h.name && h'.kind == h.kind) &&
            origFns.contains h.name then
          hits := hits.push h
    let sev := if o.costLint == "error" then "error" else "warning"
    for h in hits do IO.eprintln (h.render sev)
    if o.costLint == "error" && !hits.isEmpty then return 1
  let files ← match ← lang.emit mod o mods with
    | .ok files => pure files
    | .error code => return code
  if let some e := Leanto.Backend.Paths.fileClashBy lang.name lang.moduleFile (mods.map (·.name)) (files.map (·.1)) then
    IO.eprintln s!"error: {e}"; return 1
  -- Two modules written to one file lose one of them: Go lowercases package
  -- directories (`Probe.CaseA`, `Probe.Casea`), and on macOS and Windows any
  -- two paths that differ only in case are one file.
  let mut seen : Std.HashMap String String := {}
  for (p, _) in files do
    if let some q := seen[p.toLower]? then
      let key (n : Name) : String := (String.ofList (n.toString.toList.filter Char.isAlphanum)).toLower
      let clash := mods.toList.filter fun m => mods.any fun m' => m'.name != m.name && key m'.name == key m.name
      let which := if clash.isEmpty then "two modules" else " and ".intercalate (clash.map (s!"`{·.name}`"))
      IO.eprintln s!"leanto: {which} would be written to one file ({if q == p then p else s!"{q}, {p}"}: paths equal up to letter case); rename one"
      return 1
    seen := seen.insert p.toLower p
  if o.checkBlocks then return ← checkBlocksIn out files
  try writeOut out files
  catch e => IO.eprintln s!"error: {e}"; return 1
  return 0

/-! ## `leanto check` and `leanto summary`: Specs ↔ Proofs (Leanto/Specs.lean) -/

def specReport (args : List String) : IO (Option (Environment × Leanto.Specs.Report)) := do
  if args.isEmpty then IO.eprintln usage; return none
  -- the same project setup as `gen` (`--root`, toolchain check, search path)
  let root? ← rootRef.get
  let mods ← args.toArray.flatMapM (expandModule (root?.getD "."))
  let (sysroot, sp) ← Leanto.Host.setup root?
  initSearchPath sysroot sp
  let env ← importModules (mods.map ({ module := · })) {} (trustLevel := trustLevel) (loadExts := true)
  let r ← runCore env (Leanto.Specs.check mods.contains mods.contains)
  return some (env, r)

def checkSpecs (args : List String) : IO UInt32 := do
  let some (_, r) ← specReport args | return 2
  IO.print r.render
  return if r.ok then 0 else 1

def summary (args : List String) : IO UInt32 := do
  let some (env, r) ← specReport args | return 2
  IO.print (← runCore env (Leanto.Summary.render r).run')
  return 0

/-- Parse the options after `gen <Module> --to <lang> --out <dir>`:
`--runtime file|package` and `--no-codecs` for every language,
`--ts-imports ts|js|bare` and `--ts-runtime` (another name for `--runtime`)
for ts, `--module <path>` and `--no-go-mod` for go, `--rb-namespace <A::B>` for rb, `--package <prefix>`
for java, `--borrow-params` for rs (emit read-only parameters by
reference, `&T`/`&str`, instead of by value; off by default), and
`--cost-lint=warn|error|off` (also `--cost-lint warn|…`) for every
language: the cost lint's severity (default `warn`). -/
partial def genOptions (lang : String) : List String → GenOptions → Option GenOptions
  | [], o => some o
  | "--runtime" :: v :: rest, o => do
    if o.runtime.isSome then none
    genOptions lang rest { o with runtime := some (← Leanto.Backend.Runtime.RuntimeMode.ofString? v) }
  | "--ts-runtime" :: v :: rest, o => do
    if lang != "ts" || o.runtime.isSome then none
    genOptions lang rest { o with runtime := some (← Leanto.Backend.Runtime.RuntimeMode.ofString? v) }
  | "--ts-imports" :: v :: rest, o => do
    if lang != "ts" || o.tsImports.isSome then none
    genOptions lang rest { o with tsImports := some v }
  | "--module" :: path :: rest, o => do
    if lang != "go" || o.goModule.isSome then none
    genOptions lang rest { o with goModule := some path }
  | "--rb-namespace" :: ns :: rest, o => do
    if lang != "rb" || o.rbNamespace.isSome then none
    genOptions lang rest { o with rbNamespace := some ns }
  | "--package" :: p :: rest, o => do
    if lang != "java" || o.javaPackage.isSome then none
    genOptions lang rest { o with javaPackage := some p }
  | "--no-go-mod" :: rest, o =>
    if lang != "go" || o.noGoMod then none else genOptions lang rest { o with noGoMod := true }
  | "--borrow-params" :: rest, o =>
    if lang != "rs" || o.borrowParams then none else genOptions lang rest { o with borrowParams := true }
  | "--no-codecs" :: rest, o => if o.noCodecs then none else genOptions lang rest { o with noCodecs := true }
  | "--e2e-count" :: dir :: rest, o =>
    if o.e2eCount.isSome then none else genOptions lang rest { o with e2eCount := some dir, validate := true }
  | "--validate" :: rest, o => if o.validate then none else genOptions lang rest { o with validate := true }
  | "--require-proved" :: rest, o =>
    if o.requireProved then none else genOptions lang rest { o with requireProved := true, validate := true }
  | "--cost-lint" :: v :: rest, o =>
    if o.costLint != "warn" || !["warn", "error", "off"].contains v then none
    else genOptions lang rest { o with costLint := v }
  | "--cost-lint=error" :: rest, o =>
    if o.costLint != "warn" then none else genOptions lang rest { o with costLint := "error" }
  | "--cost-lint=off" :: rest, o =>
    if o.costLint != "warn" then none else genOptions lang rest { o with costLint := "off" }
  | "--cost-lint=warn" :: rest, o =>
    if o.costLint != "warn" then none else genOptions lang rest { o with costLint := "warn" }
  | "--proofs" :: rest, o =>
    let (ms, rest) := rest.span (!·.startsWith "--")
    if ms.isEmpty || !o.proofs.isEmpty then none else genOptions lang rest { o with proofs := ms }
  | "--records" :: rest, o =>
    let (ms, rest) := rest.span (!·.startsWith "--")
    if ms.isEmpty || !o.explored.isEmpty then none else genOptions lang rest { o with explored := ms }
  | "--explored" :: rest, o =>
    let (ms, rest) := rest.span (!·.startsWith "--")
    if ms.isEmpty || !o.explored.isEmpty then none else genOptions lang rest { o with explored := ms }
  | "--require-spec" :: rest, o =>
    if o.requireSpec.isSome then none else genOptions lang rest { o with requireSpec := some .one }
  | "--require-spec=one" :: rest, o =>
    if o.requireSpec.isSome then none else genOptions lang rest { o with requireSpec := some .one }
  | "--require-spec=any" :: rest, o =>
    if o.requireSpec.isSome then none else genOptions lang rest { o with requireSpec := some .any }
  | "--require-spec=all" :: rest, o =>
    if o.requireSpec.isSome then none else genOptions lang rest { o with requireSpec := some .all }
  | "--check" :: rest, o =>
    if o.checkBlocks then none else genOptions lang rest { o with checkBlocks := true }
  | "--json" :: "api" :: rest, o =>
    if o.jsonApi || o.noCodecs || !apiLanguages.contains lang then none
    else genOptions lang rest { o with jsonApi := true }
  | _, _ => none

/-- `leanto contract <Module> --proofs <Module|Dir>... [--md] [--records <File|Dir>...]
[--require-spec[=any|all]] [--check <contract.json>]`: each public function's
contract (Leanto/Contract.lean) as JSON, or Markdown with `--md`. `--check`
compares it with a JSON file and fails when they differ; `--require-spec`
fails (after printing) when a function does not meet `--require-spec` (one, any
or all: docs/guide.md). -/
unsafe def contractCmd : List String → IO UInt32
  | mod :: rest => do
    let mut md := false
    let mut checkFile : Option String := none
    let mut others : Array String := #[]
    let mut i := 0
    let rest := rest.toArray
    while i < rest.size do
      match rest[i]! with
      | "--md" => md := true
      | "--check" =>
        i := i + 1
        match rest[i]? with
        | some f => checkFile := some f
        | none => IO.eprintln usage; return 2
      | a => others := others.push a
      i := i + 1
    let some o := genOptions "ts" others.toList {} | IO.eprintln usage; return 2
    if o.proofs.isEmpty then
      IO.eprintln "leanto contract: --proofs <spec and proof modules> is required (without them no spec can be paired with its proof)"
      return 2
    if checkFile.isSome && !o.explored.isEmpty then
      if ← staleRecords o then return 1
    let some mods ← lowerModule mod.toName | return 1
    let cs ← match ← contractsFor mod.toName mods o with
      | .error code => return code
      | .ok cs => pure cs
    let json := Leanto.Contract.toJson mod cs
    let mut code : UInt32 := 0
    if let some f := checkFile then
      let text ← try IO.FS.readFile f catch e => IO.eprintln s!"{f}: {e}"; return 2
      match Json.parse text with
      | .error e => IO.eprintln s!"{f}: not JSON: {e}"; return 2
      | .ok old =>
        if old == json then IO.println s!"{f}: up to date"
        else
          IO.eprintln s!"{f}: stale: the contracts of {mod} differ from the ones computed now (regenerate it with `leanto contract`)"
          let names (j : Json) : List String := (((j.getObjValD "functions").getArr?.toOption.getD #[]).toList.map fun fj =>
            ((fj.getObjValD "function").getStr?.toOption.getD "?"))
          let fnsOf (j : Json) := ((j.getObjValD "functions").getArr?.toOption.getD #[])
          for fj in fnsOf json do
            let n := (fj.getObjValD "function").getStr?.toOption.getD "?"
            match (fnsOf old).find? fun g => (g.getObjValD "function").getStr?.toOption.getD "?" == n with
            | some g => if g != fj then IO.eprintln s!"  changed: {n}"
            | none => IO.eprintln s!"  new: {n}"
          for n in names old do
            unless (names json).contains n do IO.eprintln s!"  removed: {n}"
          code := 1
    else if md then IO.print (Leanto.Contract.render mod cs)
    else IO.println json.pretty
    if let some e := requireSpecError cs o then IO.eprintln e; code := 1
    return code
  | [] => do IO.eprintln usage; return 2

/-! ## `leanto explore`: models tagged `@[leanto_explore]` (Leanto/Explore) -/

/-- The longest prefix of `n` (`n` itself included) that is a built module. -/
def findModule (n : Name) : IO (Option Name) := do
  let mut cur := n
  while !cur.isAnonymous do
    try
      if ← (← findOLean cur).pathExists then return some cur
    catch _ => pure ()
    cur := cur.getPrefix
  return none

/-- `leanto explore <Module> [<model>] ...` or `leanto explore <Module>.<decl> ...`:
import the module, evaluate the `@[leanto_explore]` entries it sees (Lean's
interpreter runs the model; the search itself is compiled into leanto), and
run the explorer's command line (`Leanto.Explore.Cli`) on them. -/
unsafe def explore : List String → IO UInt32
  | [] | ["--help"] => do IO.eprintln usage; return 2
  | "--check" :: paths => do
    -- `leanto explore --check <record|dir>...`: fails on a stale record (M2)
    if paths.isEmpty then IO.eprintln usage; return 2
    -- the search path: a record is current only if the build is of its sources
    let (sysroot, sp) ← Leanto.Host.setup (← rootRef.get)
    initSearchPath sysroot sp
    let l ← Leanto.ExploreRecord.load ((← rootRef.get).getD ".") paths
    Leanto.ExploreRecord.report l
    IO.println s!"{l.fresh.size} record(s) current, {l.stale.size} not"
    return if l.stale.isEmpty then 0 else 1
  | target :: rest0 => do
    -- `--record <file>` (M2): run every property, write what was found
    let (rest, recordFile) := Id.run do
      let mut rest := #[]
      let mut f : Option String := none
      let mut i := 0
      let a := rest0.toArray
      while i < a.size do
        if a[i]! == "--record" && i + 1 < a.size && !a[i+1]!.startsWith "--" then f := some a[i+1]!; i := i + 2
        else rest := rest.push a[i]!; i := i + 1
      return (rest.toList, f)
    let (sysroot, sp) ← Leanto.Host.setup (← rootRef.get)
    initSearchPath sysroot sp
    let some mod ← findModule target.toName
      | IO.eprintln s!"leanto explore: no built module {target} or prefix of it (run `lake build` first?)"; return 2
    let env ← importModules #[{ module := mod }] {} (trustLevel := 1024) (loadExts := true)
    let decls := Leanto.Explore.exploreDecls env
    let mut found := #[]
    for d in decls do
      match env.evalConst Leanto.Explore.ModelEntry {} (Leanto.Explore.entryName d) (checkMeta := false) with
      | .ok e => found := found.push e
      | .error err => IO.eprintln s!"leanto explore: {d}: {err}"; return 2
    let entries := found.toList
    let prog := s!"leanto explore {mod}"
    let go (args : List String) : IO UInt32 :=
      match recordFile with
      | none => Leanto.Explore.Cli.run prog entries args
      | some f => do Leanto.ExploreRecord.run prog env ((← rootRef.get).getD ".") entries args f
    if entries.isEmpty then
      IO.eprintln s!"leanto explore: no model tagged @[leanto_explore] in {mod} or its imports"; return 2
    if mod.toString != target then
      return ← go (target :: rest)
    match rest, entries with
    | m :: _, _ =>
      if entries.any (Leanto.Explore.Cli.ModelEntry.answers · m) then go rest
      else if let [e] := entries then go (e.name :: rest)
      else if m == "list" then go ["list"]
      else do
        IO.eprintln s!"leanto explore: no model {m} in {mod}; known: {", ".intercalate (entries.map (·.name))}"
        return 2
    | [], [e] => go [e.name]
    | [], _ => go ["list"]

/-! ## `leanto replay`: a host's trace against the Lean model (Leanto/Workflow.lean) -/

/-- The longest prefix of `n` that is a module on the search path. -/
def moduleOf? (n : Name) : IO (Option Name) := do
  let sp ← searchPathRef.get
  let mut p := n.getPrefix
  while !p.isAnonymous do
    if (← sp.findModuleWithExt "olean" p).isSome then return some p
    p := p.getPrefix
  return none

/-- Elaborate `Leanto.Workflow.replayText <wf> "<wf>"` in `env` and evaluate
it: the replay function of the workflow named `wf`. -/
unsafe def replayFn (env : Environment) (wf : Name) : IO (Except String (String → Leanto.Workflow.Report)) := do
  let act : CoreM (Except String (String → Leanto.Workflow.Report)) := do
    let ty ← `(String → Leanto.Workflow.Report)
    let stx ← `(Leanto.Workflow.replayText $(mkIdent wf) $(quote wf.toString))
    let r ← (Elab.Term.TermElabM.run' do
      try
        let some _ := (← getEnv).find? wf | return Except.error s!"no declaration {wf}"
        let t ← Elab.Term.elabType ty
        let e ← Elab.Term.withoutErrToSorry do
          let e ← Elab.Term.elabTermEnsuringType stx t
          Elab.Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
        if e.hasMVar || e.hasSorry then return .error s!"{wf}: cannot elaborate its replay"
        return .ok (← Meta.evalExpr (String → Leanto.Workflow.Report) t e)
      catch ex => return .error s!"{wf} is not a Leanto.Workflow whose types have Leanto.EncodeJson and Leanto.DecodeJson instances: {← ex.toMessageData.toString}").run'
    return r
  runCore env act

unsafe def replay (args : List String) : IO UInt32 := do
  let (files, opts) := args.span (!·.startsWith "--")
  let (wfOpt, modOpt) ← match opts with
    | [] => pure (none, none)
    | ["--workflow", w] => pure (some w.toName, none)
    | ["--module", m] => pure (none, some m.toName)
    | ["--workflow", w, "--module", m] | ["--module", m, "--workflow", w] => pure (some w.toName, some m.toName)
    | _ => IO.eprintln usage; return 2
  if files.isEmpty then IO.eprintln usage; return 2
  let (sysroot, sp) ← Leanto.Host.setup (← rootRef.get)
  initSearchPath sysroot sp
  let mut code : UInt32 := 0
  -- one environment per module, one replay function per workflow
  let mut envs : Std.HashMap Name Environment := {}
  let mut fns : Std.HashMap Name (String → Leanto.Workflow.Report) := {}
  for file in files do
    -- a trace, or an array of traces (a vectors file)
    let text ← try IO.FS.readFile file catch e => IO.eprintln s!"{file}: {e}"; return 2
    let traces ← match Json.parse text with
      | .ok (.arr ts) => pure (ts.toList.zipIdx.map fun (t, i) => (s!"{file}[{i}]", t))
      | .ok t => pure [(file, t)]
      | .error e => IO.eprintln s!"{file}: not JSON: {e}"; return 2
    for (label, trace) in traces do
      let wf ← match wfOpt, trace.getObjVal? "workflow" with
        | some w, _ => pure w
        | none, .ok (.str w) => pure w.toName
        | none, _ => IO.eprintln s!"{label}: no \"workflow\" (the workflow's Lean name): pass --workflow <Name>"; return 2
      let fn ← match fns[wf]? with
        | some f => pure f
        | none =>
          let some mod ← match modOpt with
              | some m => pure (some m)
              | none => moduleOf? wf
            | IO.eprintln s!"{label}: no module on the search path holds {wf}: pass --module <Module>"; return 2
          let env ← match envs[mod]? with
            | some e => pure e
            | none => importModules #[{ module := mod }, { module := `Leanto.Workflow }] {} (trustLevel := 1024) (loadExts := true)
          envs := envs.insert mod env
          match ← replayFn env wf with
          | .ok f => fns := fns.insert wf f; pure f
          | .error e => IO.eprintln s!"{label}: {e}"; return 2
      -- `--workflow` overrides the trace's field (docs/workflows.md): replay
      -- checks the name the trace gives, so give it the overriding one
      let trace := match wfOpt, trace with
        | some w, .obj _ => trace.setObjVal! "workflow" (.str w.toString)
        | _, _ => trace
      let r := fn trace.compress
      IO.print s!"{label}: {r.text}"
      match r.verdict with
      | .agrees .. => pure ()
      | .diverges .. => code := max code 1
      | .invalid _ => code := 2
  return code

/-! ## Running a Lean program (`leanto eval`, `leanto vectors`): timeouts and honest deaths -/

/-- What a child Lean program did: the UInt32 Lean's `wait`/`tryWait`
returns for it, what it printed, and whether the timeout killed it.
Lean gives no separate signal report: a death by signal 9 and an honest
`exit 137` both come back as 137 (verified), so the code alone never
proves a signal. -/
structure ChildRun where
  exitCode : UInt32
  stdout : String
  stderr : String
  timedOut : Bool := false

/-- An exit code as words: `exit 3`. Never a signal claim: codes above
128 are reported as plain exits, because a program exiting 137 (or 200)
is indistinguishable, through Lean's `wait`, from one killed by a
signal. The one place a death is called a killing is the timeout path,
where `runWithTimeout` itself called `child.kill`. -/
def describeExit (code : UInt32) : String :=
  s!"exit {code}"

/-- The last `max` characters of `s` (a dead program may have printed a lot). -/
def tailStr (max : Nat) (s : String) : String :=
  if s.length ≤ max then s
  else "…" ++ (s.drop (s.length - max)).toString

/-- Run `cmd args` (through `sh -c`, `exec`ed so signals reach the program
itself, its output going to temp files so a full pipe cannot deadlock the
poll) for at most `timeoutSec` seconds (0: no limit), killing it when the
limit runs out. -/
def runWithTimeout (cmd : List String) (env : Array (String × Option String)) (timeoutSec : Nat) :
    IO ChildRun := do
  let (_, outFile) ← IO.FS.createTempFile
  let (_, errFile) ← IO.FS.createTempFile
  let script := "exec " ++ " ".intercalate (cmd.map Leanto.Scaffold.shQuote) ++
    s!" >{Leanto.Scaffold.shQuote outFile.toString} 2>{Leanto.Scaffold.shQuote errFile.toString}"
  let child ← IO.Process.spawn { cmd := "sh", args := #["-c", script], env := env }
  let mut code : Option UInt32 := none
  let mut timedOut := false
  let mut waited := 0  -- deciseconds, polled so no clock is needed
  while code.isNone do
    match ← child.tryWait with
    | some c => code := some c
    | none =>
      if timeoutSec > 0 && waited ≥ timeoutSec * 10 then
        timedOut := true
        child.kill
        code := some (← child.wait)
      else
        IO.sleep 100
        waited := waited + 1
  let stdout ← try IO.FS.readFile outFile catch _ => pure ""
  let stderr ← try IO.FS.readFile errFile catch _ => pure ""
  try IO.FS.removeFile outFile catch _ => pure ()
  try IO.FS.removeFile errFile catch _ => pure ()
  return { exitCode := code.getD 1, stdout, stderr, timedOut }

/-- Run the temp Lean program at `file` (`lean --run`) under the timeout. -/
def runLeanFile (file : System.FilePath) (sp : System.SearchPath) (sysroot : System.FilePath)
    (timeoutSec : Nat) : IO ChildRun :=
  runWithTimeout [(sysroot / "bin" / "lean").toString, "--run", file.toString]
    #[("LEAN_PATH", some (System.SearchPath.toString sp))] timeoutSec

/-- Whether `text` (a failed program's output) actually mentions a missing
codec instance, the only case where blaming `EncodeJson`/`DecodeJson` is
right. A program that died or hung usually says something else entirely. -/
def mentionsCodec (text : String) : Bool :=
  text.contains "EncodeJson" || text.contains "DecodeJson"

/-! ## `leanto eval`: an expression's value, as JSON (Leanto/Eval.lean) -/

/-- The program `leanto eval` runs: `Leanto.Eval.applyN (<expr>) "<arg>"...`
elaborated in `mod`'s namespace, its result printed. (Through `lean --run`,
Lean's own front end: elaborating and evaluating in leanto's process needs
realizations of imported constants, which `importModules` does not set up.) -/
def evalProgram (mod : Name) (expr : String) (args : Array String) (derive : Array String) : String :=
  let call := s!"Leanto.Eval.apply{args.size} ({expr})" ++ String.join (args.toList.map (" " ++ ·.quote))
  s!"import {mod}\nimport Leanto.Eval\n\n" ++ String.join (derive.toList.map (· ++ "\n")) ++ s!"\nnamespace {mod}\ndef «leanto eval» : Except String String :=\n  {call}\nend {mod}\n\n" ++
  s!"def main : IO UInt32 := do\n  match {mod}.«leanto eval» with\n  | .ok json => IO.println json; return 0\n  | .error e => IO.eprintln s!\"leanto eval: \{e}\"; return 1\n"

/-- `types` in declaration order (a module's first, then each type's position
in it), so that a type's fields' types come before it. -/
def declOrder (env : Environment) (types : Array Name) : Array Name :=
  let pos (n : Name) : Nat × Nat := match env.getModuleIdxFor? n with
    | some i => (i.toNat, ((env.header.moduleData[i.toNat]?.map (·.constNames)).getD #[]).idxOf n)
    | none => (0, 0)
  types.qsort fun a b => let (p, q) := (pos a, pos b); p.1 < q.1 || (p.1 == q.1 && p.2 < q.2)

/-- `deriving instance Leanto.<cls> for T` for each of `types` and each class
in `classes` that has no instance of its own yet (by the name Lean gives an
instance, derived or written as `instance : Leanto.<cls> T`). -/
def derivationsOf (env : Environment) (types : Array Name) (classes : List String) : Array String := Id.run do
  let mut out := #[]
  for t in declOrder env types do
    for cls in classes do
      let inst := t.getPrefix ++ Name.mkSimple s!"inst{cls}{t.getString!}"
      unless env.contains inst do out := out.push s!"deriving instance Leanto.{cls} for {t}"
  return out

/-- `derivationsOf` for every `@[leanto]` type of `mod` (what `leanto eval`
needs: `EncodeJson` and `DecodeJson`). -/
def evalDerivations (mod : Name) : IO (Array String) := do
  let env ← loadEnv mod
  let types := (Leanto.exportedDecls env).filter fun n =>
    match env.find? n with | some (.inductInfo _) => true | _ => false
  return derivationsOf env types ["EncodeJson", "DecodeJson"]

/-- Split a `--timeout SECONDS` pair out of `leanto eval`'s file list (the
default `dflt`; 0 means no limit). `except`: why not. -/
def evalTimeout : List String → Nat → Except String (Nat × List String)
  | [], d => .ok (d, [])
  | "--timeout" :: s :: rest, _ => match s.toNat? with
    | some n => match evalTimeout rest n with
      | .ok (_, files) => .ok (n, files)
      | .error e => .error e
    | none => .error s!"leanto eval: --timeout {s}: not a number"
  | "--timeout" :: [], _ => .error "leanto eval: --timeout needs a number"
  | f :: rest, d => match evalTimeout rest d with
    | .ok r => .ok (r.1, f :: r.2)
    | .error e => .error e

/-- `leanto eval <Module> <expr> [<file.json>|-]... [--timeout SECONDS]` -/
unsafe def eval : List String → IO UInt32
  | mod :: expr :: files0 => do
    let (timeoutSec, files) ← match evalTimeout files0 120 with
      | .ok r => pure r
      | .error e => IO.eprintln e; return 2
    if files.length > Leanto.Eval.maxArgs then
      IO.eprintln s!"leanto eval: at most {Leanto.Eval.maxArgs} argument files"; return 2
    let mut args := #[]
    for f in files do
      try args := args.push (← if f == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile f)
      catch e => IO.eprintln s!"leanto eval: {f}: {e}"; return 2
    let derive ← evalDerivations mod.toName
    let (sysroot, sp) ← Leanto.Host.setup (← rootRef.get)
    let (h, file) ← IO.FS.createTempFile
    h.putStr (evalProgram mod.toName expr args derive)
    h.flush
    let out ← runLeanFile file sp sysroot timeoutSec
    try IO.FS.removeFile file catch _ => pure ()
    if out.exitCode == 0 && !out.timedOut then IO.print out.stdout; return 0
    -- Lean's messages name the temporary file: name the expression instead
    if out.exitCode == 1 && !out.timedOut && out.stderr.startsWith "leanto eval:" then
      IO.eprint ((out.stdout ++ out.stderr).replace file.toString "<expr>")
    else do
      let how := if out.timedOut then
          s!"timed out after {timeoutSec} second(s) and was killed ({describeExit out.exitCode})"
        else describeExit out.exitCode
      IO.eprintln s!"leanto eval: {expr}: the Lean program {how}"
      let shown := (out.stdout ++ out.stderr).replace file.toString "<expr>"
      if mentionsCodec shown then
        IO.eprintln "leanto eval: the program's output mentions a codec: the value needs \
          Leanto.EncodeJson, the arguments Leanto.DecodeJson"
      IO.eprint (tailStr 4000 shown)
    return 1
  | _ => do IO.eprintln usage; return 2

/-! ## `leanto vectors`: conformance vectors for the exported functions

Leanto/Vectors/Plan.lean says what can be drawn from and writes the Lean
program; Leanto/Vectors.lean is its generators; Leanto/Backend/TSVectors.lean
the TypeScript replay test. The program runs under `lean --run`, as
`leanto eval` runs its own (`evalProgram`). -/

/-- The options of `leanto vectors`. -/
structure VectorOpts where
  seed : Nat := 1
  count : Nat := 100
  out : String := "vectors"
  ts : Option String := none
  fns : List String := []
  /-- regenerate in memory and compare with the files in `out` (write nothing) -/
  check : Bool := false
  /-- write the functions that can be drawn from when others are refused -/
  skipRefused : Bool := false
  /-- with `skipRefused`: exit 0 despite the skipped functions -/
  allowPartial : Bool := false
  /-- seconds the Lean program may run before it is killed (0: no limit) -/
  timeout : Nat := 120

/-- The options after the module name, or why they are wrong. -/
def parseVectorOpts : List String → VectorOpts → Except String VectorOpts
  | [], o => .ok o
  | "--seed" :: n :: rest, o => match n.toNat? with
    | some k => if k ≥ 2 ^ 64 then .error s!"--seed {n}: must be below 2^64"
      else parseVectorOpts rest { o with seed := k }
    | none => .error s!"--seed {n}: not a number"
  | "--count" :: n :: rest, o => match n.toNat? with
    | some k => if k == 0 then .error "--count must be at least 1"
      else parseVectorOpts rest { o with count := k }
    | none => .error s!"--count {n}: not a number"
  | "--out" :: d :: rest, o => parseVectorOpts rest { o with out := d }
  | "--ts" :: d :: rest, o => parseVectorOpts rest { o with ts := some d }
  | "--fn" :: f :: rest, o => parseVectorOpts rest { o with fns := o.fns ++ [f] }
  | "--check" :: rest, o => parseVectorOpts rest { o with check := true }
  | "--skip-refused" :: rest, o => parseVectorOpts rest { o with skipRefused := true }
  | "--allow-partial" :: rest, o => parseVectorOpts rest { o with allowPartial := true }
  | "--timeout" :: n :: rest, o => match n.toNat? with
    | some k => parseVectorOpts rest { o with timeout := k }
    | none => .error s!"--timeout {n}: not a number"
  | a :: _, _ => .error s!"unknown or incomplete option: {a}"

/-- Where a declaration is, for messages (`file:line`). -/
def locOf (f : Leanto.IR.FnDecl) : String :=
  match f.source with
  | some l => s!"{l.file}:{l.line}"
  | none => toString f.name

/-- `--check`: each of `files` (name, text) must be the file `out/name` already
holds, byte for byte. Says what differs (the first differing line; a header
line names its versions) and returns whether all are equal. -/
def checkVectorFiles (out : System.FilePath) (files : Array (String × String)) : IO Bool := do
  let mut ok := true
  for (name, text) in files do
    let file := out / name
    let kind ← entryType? file
    let old ← if kind == some .file then IO.FS.readFile file else pure ""
    if old == text then continue
    ok := false
    if old.isEmpty then
      IO.eprintln s!"leanto vectors --check: {file} is missing (regenerate: leanto vectors without --check)"
      continue
    let a := old.splitOn "\n"
    let b := text.splitOn "\n"
    let n := (a.zip b).findIdx? (fun (x, y) => x != y) |>.getD (min a.length b.length)
    let shown (xs : List String) : String := ((xs.getD n "(end of file)").take 300).toString
    IO.eprintln s!"leanto vectors --check: {file} differs from a regeneration, first at line {n + 1}:"
    IO.eprintln s!"  committed: {shown a}"
    IO.eprintln s!"  regenerated: {shown b}"
  return ok

/-- What the vector program printed: the vector lines, the functions it
refused while drawing (`Leanto.Vectors.refused`), with the reasons, and the
progress markers (`Leanto.Vectors.drawLine`) printed before each draw. -/
structure RunOutput where
  vectors : Array (String × String)  -- (function, line)
  refused : Array (String × String)  -- (function, reason)
  drawing : Array (String × Nat) := #[]  -- (function, draw index), in order

/-- The `(function, draw)` markers in `line`, if it is one. -/
def drawOf (line : String) : Option (String × Nat) :=
  match Lean.Json.parse line with
  | .ok j => match j.getObjValAs? String "draw", j.getObjValAs? Nat "index" with
    | .ok f, .ok i => some (f, i)
    | _, _ => none
  | .error _ => none

/-- The last draw the program announced in `text` (partial output of a
program that died counts: its last line may be truncated and is skipped). -/
def lastDraw? (text : String) : Option (String × Nat) :=
  (text.splitOn "\n").filterMap drawOf |>.getLast?

def parseRunOutput (text : String) : Except String RunOutput := do
  let mut vs := #[]
  let mut rs := #[]
  let mut ds := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    if let some d := drawOf line then ds := ds.push d; continue
    let j ← Lean.Json.parse line
    if let .ok r := j.getObjValAs? String "refused" then
      rs := rs.push (r, (← j.getObjValAs? String "reason"))
    else
      vs := vs.push ((← j.getObjValAs? String "fn"), line)
  return { vectors := vs, refused := rs, drawing := ds }

/-- `leanto vectors <Module> [--seed N] [--count N] [--out DIR] [--ts DIR] [--fn NAME]...
[--skip-refused [--allow-partial]] [--timeout SECONDS] [--check]`. Refusals: see proposals/vectors.md. -/
unsafe def vectors : List String → IO UInt32
  | mod :: rest => do
    let opts ← match parseVectorOpts rest {} with
      | .ok o => pure o
      | .error e => IO.eprintln s!"leanto vectors: {e}"; return 2
    if opts.allowPartial && !opts.skipRefused then
      IO.eprintln "leanto vectors: --allow-partial needs --skip-refused"; return 2
    -- one import for the whole run (as `leanto batch`: importing clears the
    -- right to import with initializers again, and frees nothing)
    batchRef.set true
    let env ← loadEnv mod.toName
    let some mods ← lowerModule mod.toName | return 1
    -- every exported function of the modules lowered, in name order
    let all : Array (Name × Leanto.IR.FnDecl) := (mods.toList.flatMap fun m =>
      (m.fns.filter (·.exported)).map (m.name, ·)).toArray
    let all := all.qsort fun a b => a.2.name.toString < b.2.name.toString
    for f in opts.fns do
      unless all.any (·.2.name.toString == f) do
        IO.eprintln s!"leanto vectors: --fn {f}: not an exported function of {mod} or the modules it imports"; return 2
    let selected := if opts.fns.isEmpty then all
      else all.filter (fun (_, f) => opts.fns.contains f.name.toString)
    if selected.isEmpty then
      IO.eprintln s!"leanto vectors: no exported (@[leanto]) function in {mod}"; return 1
    -- refusals before the run: refused whole, or skipped
    let decls := Leanto.Vectors.Plan.Decls.ofModules mods
    let mut skipped : Array (String × String) := #[]
    let mut refusedNow : Array (String × String) := #[]
    for (_, f) in selected do
      if let some why := Leanto.Vectors.Plan.refusal decls f then
        refusedNow := refusedNow.push (f.name.toString, s!"{locOf f}: {why}")
    let mut kept := selected
    unless refusedNow.isEmpty do
      for (f, why) in refusedNow do
        IO.eprintln s!"leanto vectors: {f} ({why}): not generated"
      unless opts.skipRefused do
        IO.eprintln s!"leanto vectors: {refusedNow.size} function(s) refused; nothing written (--fn NAME selects others, --skip-refused writes the rest)"
        return 1
      skipped := refusedNow
      kept := selected.filter fun (_, f) => !refusedNow.any (·.1 == f.name.toString)
    if kept.isEmpty then
      IO.eprintln s!"leanto vectors: every function of {mod} is refused"; return 1
    let roots := kept.toList.flatMap fun (_, f) => f.ret :: f.params.map (·.2)
    let tyNames := Leanto.Vectors.Plan.closure decls roots
    let typeDecls := tyNames.filterMap fun n =>
      decls.types[n]?.map (·, decls.invariants.getD n #[])
    let derive := derivationsOf env tyNames ["EncodeJson"]
    let program := Leanto.Vectors.Plan.program mod.toName opts.seed.toUInt64 opts.count typeDecls derive
      (kept.map (·.2))
    let (sysroot, sp) ← Leanto.Host.setup (← rootRef.get)
    let (h, file) ← IO.FS.createTempFile
    h.putStr program
    h.flush
    let out ← runLeanFile file sp sysroot opts.timeout
    try IO.FS.removeFile file catch _ => pure ()
    unless out.exitCode == 0 && !out.timedOut do
      -- report what actually happened: the exit (or the timeout), and the
      -- draw the program had announced when it died or hung -- not a codec
      let how := if out.timedOut then
          s!"timed out after {opts.timeout} second(s) and was killed ({describeExit out.exitCode}; --timeout 0 removes the limit)"
        else describeExit out.exitCode
      let place := match lastDraw? out.stdout with
        | some (f, i) => s!" while drawing {f}, draw {i} (0-based, of {opts.count})"
        | none => " before any draw (the program never ran: elaborating it failed?)"
      IO.eprintln s!"leanto vectors: {mod}: the Lean program {how}{place}; nothing written"
      let shown := (out.stdout ++ out.stderr).replace file.toString "<vectors program>"
      if mentionsCodec shown then
        IO.eprintln "leanto vectors: the program's output mentions a codec: a function's \
          result or argument type needs Leanto.EncodeJson"
      IO.eprint (tailStr 4000 shown)
      return 1
    let parsed ← match parseRunOutput out.stdout with
      | .ok r => pure r
      | .error e => IO.eprintln s!"leanto vectors: {mod}: Lean printed what is not a vector line ({e}):"; IO.eprint out.stdout; return 1
    -- functions refused while drawing (a precondition no draw met)
    for (f, why) in parsed.refused do
      IO.eprintln s!"leanto vectors: {f}: not generated: {why}"
      unless opts.skipRefused do
        IO.eprintln s!"leanto vectors: {parsed.refused.size} function(s) refused while drawing; nothing written (--skip-refused writes the rest)"
        return 1
      skipped := skipped.push (f, why)
    let drawn := kept.filter fun (_, f) => !parsed.refused.any (·.1 == f.name.toString)
    -- every drawn function has exactly `count` vectors, and nothing else
    let lines := parsed.vectors.filter fun (f, _) => drawn.any (·.2.name.toString == f)
    for (_, f) in drawn do
      let n := (lines.filter (·.1 == f.name.toString)).size
      unless n == opts.count do
        IO.eprintln s!"leanto vectors: {mod}: {f.name}: {n} vectors where {opts.count} were expected"; return 1
    let stem := mod.toName.toString (escape := false)
    let header := Leanto.Vectors.Plan.headerLine mod.toName opts.seed.toUInt64 opts.count
    let mut files := #[(stem ++ ".jsonl", String.join ((header :: lines.toList.map (·.2)).map (· ++ "\n")))]
    if let some ts := opts.ts then
      let base ← IO.currentDir
      let outAbs ← Leanto.Scaffold.absolutePath base.toString opts.out
      let tsAbs ← Leanto.Scaffold.absolutePath base.toString ts
      let rel := Leanto.Scaffold.relativePath outAbs tsAbs
      let hdr := s!"@generated by leanto vectors from {mod} (seed {opts.seed}, {opts.count} per function): \
        Lean's results, replayed. Do not edit."
      files := files.push (stem ++ ".test.ts",
        Leanto.Backend.TSVectors.replayTest stem hdr rel mods (drawn.map fun (m, f) => (m, f)))
    unless skipped.isEmpty do
      IO.eprintln s!"leanto vectors: {skipped.size} function(s) skipped: {", ".intercalate (skipped.toList.map (·.1))}"
    let failed := !skipped.isEmpty && !opts.allowPartial
    if opts.check then
      let base ← IO.currentDir
      let outAbs ← Leanto.Scaffold.absolutePath base.toString opts.out
      let same ← checkVectorFiles (System.FilePath.mk outAbs) files
      return if same && !failed then 0 else 1
    try writeOut opts.out files
    catch e => IO.eprintln s!"leanto vectors: {e}"; return 1
    return if failed then 1 else 0
  | _ => do IO.eprintln usage; return 2

/-- `leanto batch <file>`: run many commands in one process, so the module
they name is imported and lowered once rather than once per command
(bin/test's generation step). Every line names the same module: an
imported environment is not freed, so run one batch per module. Each line is
`<stdout file>\t<stderr file>\t<command and arguments, separated by spaces>`
(an empty file name discards that output; `#` starts a comment line); for
each, one line `<exit code>\t<line>` is printed. Exit 0 once every line ran. -/
unsafe def batch (run : List String → IO UInt32) (file : System.FilePath) : IO UInt32 := do
  batchRef.set true
  let open_ (p : String) : IO IO.FS.Stream := do
    if p.isEmpty then return IO.FS.Stream.ofBuffer (← IO.mkRef {})
    if let some d := (p : System.FilePath).parent then IO.FS.createDirAll d
    return IO.FS.Stream.ofHandle (← IO.FS.Handle.mk p .write)
  let out ← IO.getStdout
  for line in (← IO.FS.lines file) do
    if line.all Char.isWhitespace || line.startsWith "#" then continue
    let [o, e, cmd] := line.splitOn "\t"
      | IO.eprintln s!"leanto batch: not <stdout>\t<stderr>\t<command>: {line}"; return 2
    let args := (cmd.splitOn " ").filter (!·.isEmpty)
    -- one module per batch: an imported environment is never freed (Fixtures'
    -- takes 1.6 GB), so a second one would only add to it
    if let some (m, _) ← envCache.get then
      if args[1]?.map String.toName != some m then
        IO.eprintln s!"leanto batch: every line must name {m} (one module per batch): {line}"; return 2
    let (so, se) := (← open_ o, ← open_ e)
    let oldOut ← IO.setStdout so
    let oldErr ← IO.setStderr se
    -- (importing clears it again)
    enableInitializersExecution
    let code ← try run args catch ex => do
      IO.eprintln s!"uncaught exception: {ex}"
      pure 1
    so.flush; se.flush
    _ ← IO.setStdout oldOut
    _ ← IO.setStderr oldErr
    out.putStrLn s!"{code}\t{cmd}"
    out.flush
  return 0

/-- `gen`'s language: one this executable was built with. -/
def findLang (langs : List Lang) (code : String) : Except String Lang :=
  match langs.find? (·.code == code) with
  | some l => .ok l
  | none =>
    if ["ts", "rb", "py", "go", "java", "rs"].contains code then
      .error s!"leanto: this executable generates {", ".intercalate (langs.map (·.name))} only: \
        for --to {code}, run `lake exe leanto-{code}` (or `lake exe leanto`, every language)"
    else .error usage

unsafe def run (langs : List Lang) : List String → IO UInt32
  | ["list", mod] => do
    let env ← loadEnv mod.toName
    for n in Leanto.exportedDecls env do
      IO.println n
    return 0
  | ["list", "--subset", mod] => listSubset mod.toName
  | ["dump-ir", mod] => dumpIr mod.toName
  | ["dump-ir", "--plain", mod] => dumpIr mod.toName (plain := true)
  | ["dump-ir", "--lean", mod] => dumpLean mod.toName
  | ["typecheck", mod] => typecheckCmd mod.toName false
  | ["typecheck", "--verbose", mod] => typecheckCmd mod.toName true
  | ["typecheck", "--verbose", "--seq-kinds", mod] => typecheckCmd mod.toName true (seqKinds := true)
  | ["validate", mod] => validateCmd mod.toName false
  | ["validate", "--verbose", mod] => validateCmd mod.toName true
  | "gen" :: mod :: "--to" :: code :: "--out" :: out :: opts =>
    match findLang langs code, genOptions code opts {} with
    | .ok lang, some o =>
      if lang.optionsOk o then gen lang mod.toName out o else do IO.eprintln usage; return 2
    | .error e, _ => do IO.eprintln e; return 2
    | _, none => do IO.eprintln usage; return 2
  | "init" :: rest => Leanto.Scaffold.main rest
  | "check" :: rest => checkSpecs rest
  | "summary" :: rest => summary rest
  | "contract" :: rest => contractCmd rest
  | "eval" :: rest => eval rest
  | "vectors" :: rest => vectors rest
  | "explore" :: rest => explore rest
  | "replay" :: rest => unsafe replay rest
  | ["batch", file] => batch (run langs) file
  | _ => do
    IO.eprintln usage
    return 2

/-- Every command but `--version` imports the host's modules with their
environment extensions loaded (`loadExts := true`: the `@[leanto]` attribute,
matcher info, instances), which Lean allows only after
`enableInitializersExecution`, because loading them runs the `initialize`
declarations of the imported modules. So leanto runs the host project's
initializers, as `lean` and `lake build` do: run it only on projects whose
code you would build (SECURITY.md, "Running leanto on a project"). -/
unsafe def main (langs : List Lang) (args : List String) : IO UInt32 := do
  enableInitializersExecution
  match args with
  | ["--version"] =>
    IO.println s!"leanto {Leanto.Host.version} (Lean {Lean.versionString})"; return 0
  | "--root" :: dir :: rest => rootRef.set (some dir); run langs rest
  | _ => run langs args

end Leanto.Cli
