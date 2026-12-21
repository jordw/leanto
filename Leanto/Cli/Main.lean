import Lean
import Leanto
import Leanto.Eval
import Leanto.Machine.Compiled
import Leanto.Cli.Scaffold
import Leanto.Contract
import Leanto.ExploreRecord
import Leanto.Cli.SchemaCmd
import Leanto.Machine.Gate

/-!
# The `leanto` command line

Every command but `gen`, which is in Leanto/Cli/Gen.lean (Main.lean joins them).
-/

open Lean

namespace Leanto.Cli

def usage : String :=
  "usage: leanto [--root <dir>] <command>            <dir>: the host Lean project (default: .)
       leanto --version
       leanto gen <Module> --to ts|rb|py|go|rs|java --out <dir> [options]
                                                  the code of the module's @[leanto] functions, each
                                                  proved to return what the Lean returns (leanto gen --help)
       leanto list <Module>                       list declarations tagged @[leanto]
       leanto check <Module|Dir>...               every Spec.* has a proof without sorry or extra axioms,
                                                  and every @[leanto_machine] in the named modules runs
                                                  (Leanto.Machine: BFS over the bounded model, certificates
                                                  re-checked); both parts always run, exit 1 if either fails
                                                  (a failing machine prints the shortest trace), exit 3 if a
                                                  machine is INCONCLUSIVE (bound), exit 2 on usage errors
       leanto summary <Module|Dir>...             Markdown summary of the specs, for a PR description
       leanto review <Module|Dir>... [--format text|markdown|json] [--lean]
                                                  each spec in English (generated from its elaborated
                                                  Lean statement), with its proof status from the check
                                                  above, locations and rendering status; --lean adds the
                                                  Lean to the text format (markdown and json always have it)
       leanto explore <Module> [<model>] [--<bound> N]... [--depth D] [--max-states M] [--timeout S]
                      [--exact] [--no-symmetry] [--json] [query]
                                                  explore a model tagged @[leanto_explore] (Leanto.Explore):
                                                  check (default) | violates P | witness P | differ P Q
                                                  | scenario ACTION... | explore | list
       leanto explore <Module> <model> [--<bound> N]... --record <file>
                                                  run every property and write a record
       leanto explore --check <record|dir>...     fail on a record whose source or leanto version changed
       leanto replay <trace.json>... [--workflow <Name>] [--module <Module>]
                                                  run a trace a host recorded through the Lean
                                                  workflow; report the first step that differs
                                                  (exit 1), or that it agrees (exit 0)
       leanto schema diff <old.json> <new.json>  incompatible changes exit 1, additions exit 0
       leanto api <schema.json>                   each operation's inputs, output, guarantees, targets
       leanto eval <Module> <expr> [<file.json>|-]... [--timeout SECONDS]
                                                  print <expr>'s value as JSON, applied to arguments
                                                  decoded from the files (- is stdin)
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
  /-- `--explored <File|Dir>...`: exploration records (`leanto explore --record`). -/
  explored : List String := []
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
before anything is imported: see `Leanto.Host.ensureBuilt`. -/
def refreshBuild (sysroot : System.FilePath) (mods : Array Name) : IO Unit := do
  Leanto.Host.ensureBuilt ((← rootRef.get).getD ".") sysroot mods

/-- Import `mod` with environment extensions loaded: without `loadExts`, the
`@[leanto]` attribute, matcher info, instances and equation lemmas are missing. -/
unsafe def loadEnv (mod : Name) : IO Environment := do
  let (sysroot, sp) ← Leanto.Host.setup (← rootRef.get)
  initSearchPath sysroot sp
  refreshBuild sysroot #[mod]
  enableInitializersExecution
  importModules #[{ module := mod }] {} (trustLevel := trustLevel) (loadExts := true)

def runCore (env : Environment) (x : CoreM α) : IO α := do
  let (a, _) ← x.toIO { fileName := "<leanto>", fileMap := default } { env }
  return a

/-- The name of the file in `--out` that lists what the last run wrote. -/
def manifestName : String := ".leanto-files"

/-- A line of the manifest: a path, and after a tab the modules it was written for (none: the whole run). -/
def manifestEntry (line : String) : String × List String :=
  match line.splitOn "\t" with
  | p :: o :: _ => (p, (o.splitOn " ").filter (· != ""))
  | _ => (line, [])

/-- What the manifest in `out` lists. -/
def readManifest (out : System.FilePath) : IO (Array (String × List String)) := do
  let manifest := out / manifestName
  match ← try pure (some (← manifest.symlinkMetadata).type) catch | .noFileOrDirectory .. => pure none | e => throw e with
  | none => return #[]
  | some .file => return (← IO.FS.lines manifest).map manifestEntry
  | some _ => throw <| IO.userError s!"{manifest}: not a regular file (a symlink or a directory)"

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
manifest in place, which a rerun repairs.

With `owner` (a module), the files are that module's: what the manifest lists for
other modules stays, and a file of several modules (the runtime) is stale only
when none is left. -/
def writeOut (out : System.FilePath) (files : Array (String × String)) (owner : Option String := none) : IO Unit := do
  let paths := files.map (·.1)
  IO.FS.createDirAll out
  let manifest := out / manifestName
  let listed ← readManifest out
  let old := listed.map (·.1)
  -- another module's files, which stay
  let others : Array (String × List String) := match owner with
    | none => #[]
    | some o => listed.filterMap fun (p, os) =>
      let os := os.filter (· != o)
      if os.isEmpty then none else some (p, os)
  let line (p : String) : String :=
    -- the owner joins only the files this run writes; a preserved file
    -- keeps the modules it was written for (else owners accumulate and
    -- repeated/multi-model gens are not idempotent)
    let os := ((others.find? (·.1 == p)).map (·.2)).getD [] ++
      (if paths.contains p then owner.toList else [])
    if os.isEmpty then p else s!"{p}\t{" ".intercalate os}"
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
      ((paths ++ (others.map (·.1)).filter (!paths.contains ·)).qsort (· < ·)).toList.map (line · ++ "\n")
    -- Replace targets with whole files, then remove stale files (last).
    for (path, src) in staged do
      let some file ← underOut out path (create := true) | unreachable!
      match ← entryType? file with
      | none | some .file => IO.FS.rename src file
      | some _ => throw <| IO.userError <|
          s!"{file}: not a regular file (a symlink or a directory): leanto writes only inside {out}"
      if (← IO.getEnv "LEANTO_VERBOSE").isSome && (← IO.getEnv "LEANTO_VERBOSE") != some "0" then IO.println s!"wrote {file}"
    for p in old do
      if p.isEmpty || paths.contains p || others.any (·.1 == p) then continue
      try
        let some file ← underOut out p (create := false) | continue
        match ← entryType? file with
        | none => pure ()
        | some .file =>
          IO.FS.removeFile file
          if (← IO.getEnv "LEANTO_VERBOSE").isSome && (← IO.getEnv "LEANTO_VERBOSE") != some "0" then IO.println s!"removed {file}"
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

/-- The contracts of the public functions `fnsSrc` of `mod` (each with its
source): the specs of `o.proofs` that mention each, with their proofs checked as
`leanto check` does. `.error` (exit code 1, the problems printed) when a
listed spec has no proof, a `sorry` or a non-standard axiom. -/
unsafe def contractsFor (mod : Name) (fnsSrc : Array (Name × String)) (o : ContractOptions) :
    IO (Except UInt32 (Array Leanto.Contract.FnContract × Std.HashMap String String)) := do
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
  refreshBuild sysroot want
  let env ← match ← proofsEnvCache.get with
    | some (ms, env) => if ms == want then pure env else
        importModules (want.map ({ module := · })) {} (trustLevel := trustLevel) (loadExts := true)
    | none => do
        let env ← importModules (want.map ({ module := · })) {} (trustLevel := trustLevel) (loadExts := true)
        proofsEnvCache.set (some (want, env))
        pure env
  let fns : Std.HashSet Name := fnsSrc.foldl (init := {}) fun s (f, _) => s.insert f
  let (a, refined, constants) ← runCore env do
    let r ← Leanto.Specs.check proofMods.contains proofMods.contains
    let a ← Leanto.Contract.analyze r fns proofMods.contains
    let refined ← (Leanto.Contract.refinedParams fns.toArray).run'
    let constants ← (Leanto.Contract.constantFns fns.toArray).run'
    pure (a, refined, constants)
  -- warnings (Leanto.Vacuous): a proved spec that says nothing; never a failure
  for w in a.warnings do IO.eprintln w
  unless a.problems.isEmpty do
    for p in a.problems do IO.eprintln p
    return .error 1
  -- extension point (M2, M3): explorations that name a function, and the
  -- assumption kits a spec's statement uses, join `refs` and `explored` here
  let (exps, notes) := Leanto.ExploreRecord.explored env fns recs.fresh
  for n in notes do IO.eprintln n
  -- each spec's doc comment, as `leanto summary` reports it (for `--emit-schema`'s guarantees)
  let specNames := (a.refs.map (·.2.name)).toList.eraseDups
  let docs ← runCore env do
    let mut out : Std.HashMap String String := {}
    for n in specNames do
      let flat (d : String) : String :=
        " ".intercalate ((d.trimAscii.toString.splitOn "\n").map fun l => l.trimAscii.toString)
      let doc := ((← findDocString? (← getEnv) n.toName).map flat).getD ""
      out := out.insert n doc
    pure out
  return .ok (Leanto.Contract.build fnsSrc a.refs refined (explored := Leanto.ExploreRecord.byFunction exps) constants, docs)

/-- `--require-spec`: the public functions that do not meet the gate, as an
error text, or `none`. `=all` also names each spec of such a function that is
not a proof (tested only, proved under assumptions, or vacuous). -/
def requireSpecError (cs : Array Leanto.Contract.FnContract) (o : ContractOptions)
    (model : String := "") : Option String :=
  o.requireSpec.bind fun gate =>
    let bad := Leanto.Contract.lacking cs gate
    if bad.isEmpty then none else
      let src (c : Leanto.Contract.FnContract) := if c.source.isEmpty then "" else s!" ({c.source})"
      -- how to fix it, under the model convention (`model` is the model's
      -- folder path, e.g. `Placement`): a spec in its Spec.lean, a proof in
      -- its Proof.lean
      let fix (c : Leanto.Contract.FnContract) : String :=
        if model.isEmpty then "" else
          let specs := (c.specs.filter (·.position == .result)).map (·.name)
          if specs.isEmpty then
            s!"    add a spec in {model}/Spec.lean and its proof in {model}/Proof.lean\n"
          else
            s!"    prove {", ".intercalate specs.toList} in {model}/Proof.lean\n"
      match gate with
      | .all =>
        some <| s!"error: --require-spec=all: {bad.size} public function(s) not meeting it (every spec proved):\n" ++
          String.join (bad.toList.map fun c =>
            s!"  {c.fn}{src c}: {c.statusLabel}\n" ++
            String.join ((c.specs.filter (!·.isProof)).toList.map fun s =>
              s!"    {s.name} ({s.file}{if s.line == 0 then "" else s!":{s.line}"}): {s.statusText}\n") ++ fix c)
      | _ =>
        let any := gate == .any
        let need := if any then "a spec (proved, or tested only)" else "a proved spec"
        some <| s!"error: --require-spec{if any then "=any" else ""}: {bad.size} public function(s) without {need}:\n" ++
          String.join (bad.toList.map fun c => s!"  {c.fn}{src c}: {c.statusLabel}\n" ++ fix c)

/-- `gen --check`: the contract blocks of the generated `files` against the
ones already in `out`. Prints each stale block's first differing line. A
committed file whose blocks would no longer be generated (the file is still
written without them, or is no longer written: `.leanto-files` lists it) is
stale too: its blocks claim what the code no longer says. -/
def checkBlocksIn (out : System.FilePath) (files : Array (String × String)) (owner : Option String := none) : IO UInt32 := do
  let mut stale := 0
  let mut blocks := 0
  let committedText (path : String) : IO String := do
    let some file ← underOut out path (create := false) | return ""
    match ← entryType? file with
      | some .file => IO.FS.readFile file
      | _ => pure ""
  for (path, text) in files do
    let fresh := Leanto.Contract.contractBlocks text
    if fresh.isEmpty then
      let old := Leanto.Contract.contractBlocks (← committedText path)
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
    let old := Leanto.Contract.contractBlocks committed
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
    for (p, os) in (← IO.FS.lines manifest).map manifestEntry do
      if p.isEmpty || paths.contains p || (owner.isSome && os.any (some · != owner)) then continue
      let old := Leanto.Contract.contractBlocks (← try committedText p catch _ => pure "")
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
def staleRecords (o : ContractOptions) : IO Bool := do
  -- the search path: a record is current only if the build is of its sources
  let (sysroot, sp) ← Leanto.Host.setup (← rootRef.get)
  initSearchPath sysroot sp
  let l ← Leanto.ExploreRecord.load ((← rootRef.get).getD ".") o.explored
  Leanto.ExploreRecord.report l
  return !l.stale.isEmpty

unsafe def specReport (args : List String) : IO (Option (Environment × Leanto.Specs.Report)) := do
  if args.isEmpty then IO.eprintln usage; return none
  -- the same project setup as `gen` (`--root`, toolchain check, search path)
  let root? ← rootRef.get
  let mods ← args.toArray.flatMapM (expandModule (root?.getD "."))
  let (sysroot, sp) ← Leanto.Host.setup root?
  initSearchPath sysroot sp
  -- a prior import in this process cleared it: `importModules
  -- (loadExts := true)` needs it set again
  refreshBuild sysroot mods
  enableInitializersExecution
  let env ← importModules (mods.map ({ module := · })) {} (trustLevel := trustLevel) (loadExts := true)
  let r ← runCore env (Leanto.Specs.check mods.contains mods.contains)
  return some (env, r)

/-- Whether built module `m` imports, directly or through other modules not
already in `env`, one of `mods`: the environment's own module index prunes
the walk (a module `env` already imported cannot import `mods`, which come
later). A module of the same name from an older layout does not: it imports
the old modules. -/
unsafe def importsAny (env : Environment) (mods : Array Name) (m : Name) : IO Bool := do
  let known := env.header.moduleNames
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[m]
  while let some x := stack.back? do
    stack := stack.pop
    if seen.contains x then continue
    seen := seen.insert x
    if x != m && mods.contains x then return true
    if x != m && known.contains x then continue
    -- the region stays mapped: the names read from it are used below
    let (data, _) ← readModuleData (← findOLean x)
    stack := stack ++ data.imports.map (·.module)
  return false

/-- Where the declaration `proof`, named by a machine's `provedSymmetry` and
not in `env` (the import of `mods`), lives: a built module that imports one
of `mods`, never one chosen by the name alone. The candidates are the
built modules named by prefixes of `proof` (the symmetry proof usually sits
in a module that imports the machine's, named after it); a candidate that
does not import any of `mods` (a stale build output of an earlier module
layout, say) is never imported, and if no candidate qualifies the result
says why, so the machine is refused with that reason. `.ok none`: no
module of that name is built at all. -/
unsafe def findProofModule (env : Environment) (mods : Array Name) (proof : Name) :
    IO (Except String (Option Name)) := do
  let mut cur := proof
  let mut stale : Array String := #[]
  while !cur.isAnonymous do
    let sp ← searchPathRef.get
    if let some path ← sp.findModuleWithExt "olean" cur then
      if mods.contains cur then pure ()
      else if ← importsAny env mods cur then return .ok (some cur)
      else stale := stale.push s!"{cur} ({path}) does not import {", ".intercalate (mods.toList.map toString)}"
    cur := cur.getPrefix
  if stale.isEmpty then return .ok none
  return .error s!"the built module {"; ".intercalate stale.toList}: a stale build output of a moved or renamed module? Rebuild it"

/-- Import, alongside `env0` (the import of `mods`), the built modules that
declare the `proofs` it lacks (`findProofModule`). Returns the environment
and, per proof that cannot be had, the reason: a stale candidate, or an
import that failed (a module whose declarations clash with `mods`'s).
Nothing is skipped silently: `gateMachine` refuses the machine with the
reason. -/
unsafe def importProofModules (env0 : Environment) (mods : Array Name) (proofs : Array Name) :
    IO (Environment × Array (Name × String)) := do
  let mut extra : Array Name := #[]
  let mut want : Array (Name × Name) := #[]
  let mut notes : Array (Name × String) := #[]
  for p in proofs do
    if (env0.find? p).isSome then continue
    match ← findProofModule env0 mods p with
    | .ok (some m) => want := want.push (p, m); unless extra.contains m do extra := extra.push m
    | .ok none => pure ()
    | .error why => notes := notes.push (p, why)
  if extra.isEmpty then return (env0, notes)
  refreshBuild (← Leanto.Host.sysroot ((← rootRef.get).getD ".")) extra
  enableInitializersExecution
  try
    let env ← importModules ((mods ++ extra).map ({ module := · })) {} (trustLevel := trustLevel) (loadExts := true)
    return (env, notes)
  catch e =>
    return (env0, notes ++ want.map fun (p, m) => (p, s!"importing the built module {m} failed: {e}"))

/-- Whether `proof` validates as machine `decl`'s proved symmetry:
the declaration exists (a safe definition or a theorem, never an
axiom), depends only on the standard axioms, and its type is exactly
`decl.IsSymmetryOn Good c` for some `Good` and the machine's own
`canon` `c` — the machine argument definitionally the tagged machine
declaration, and `some c` definitionally the machine's `canon`
projection. Anything else (a missing or ill-typed or non-standard
name) does not validate, and the machine is refused rather than
trusted. -/
unsafe def validSymmetryProof (env : Environment) (decl proof : Name) : IO Bool := do
  let some ci := env.find? proof | return false
  match ci with
  | .thmInfo _ => pure ()
  | .defnInfo v => if v.safety != .safe then return false
  | _ => return false
  let (head, args) := ci.type.consumeMData.getAppFnArgs
  unless head == ``Leanto.Machine.IsSymmetryOn && args.size == 5 do
    return false
  let mArg := args[2]!
  let cArg := args[4]!
  let axs ← runCore env (collectAxioms proof)
  if axs.any (fun ax => !Leanto.Specs.standardAxioms.contains ax) then return false
  try
    let ok ← runCore env (do
      let x ← (Elab.Term.TermElabM.run' do
        let declE := Expr.const decl []
        let hm ← Meta.isDefEq mArg declE
        let canonOpt ← Meta.mkAppM ``Leanto.Machine.canon #[declE]
        let someC ← Meta.mkAppM ``Option.some #[cArg]
        let hc ← Meta.isDefEq someC canonOpt
        return hm && hc).run'
      return x)
    return ok
  catch _ => return false

/-- The one validation both `leanto check` and `leanto machines check` run
before a machine's search: the trust gate (`Leanto.MachineGate.refusal`) and,
for a machine naming a `provedSymmetry`, `validSymmetryProof`. `.ok b`: run it
(`b` is whether a proof validated, the only way the runtime audit is skipped);
`.error text`: refused, with the line to print. -/
unsafe def gateMachine (env : Environment) (decl : Name) (e : Leanto.MachineEntry)
    (notes : Array (Name × String) := #[]) : IO (Except String Bool) := do
  if let some why ← runCore env (Leanto.MachineGate.refusal env decl) then
    return .error s!"{decl}: REFUSED: {why}\n"
  match e.symmetryProof with
  | none => return .ok false
  | some p =>
    if ← validSymmetryProof env decl p.toName then return .ok true
    return .error (s!"{decl}: REFUSED: `provedSymmetry` {p} does not validate: it must name a declaration of type " ++
      "exactly `IsSymmetryOn Good canon` for this machine and its `canon`, with standard axioms only " ++
      "(the symmetry proof's module must be built; it is imported if found) — the runtime audit is not skipped on trust\n" ++
      match notes.find? (·.1 == p.toName) with
      | some (_, why) => s!"{decl}: {why}\n"
      | none => "")

/-- Run every `@[leanto_machine]` declared in `mods`, in the already
imported `env`: `(machineModules, code)` — the named modules declaring a
machine, and 1 if any machine failed, else 3 if any was inconclusive at
the bound (`INCONCLUSIVE (bound)`; 2 is already this command's
usage-error code), else 0. Each machine's entry runs the compiled
search and re-checks both certificates before reporting
(Leanto.Machine). A found machine never skips the spec check: `checkCmd`
runs both. -/
unsafe def runMachines (mods : Array Name) (env : Environment)
    (notes : Array (Name × String) := #[]) : IO (Array Name × UInt32) := do
  -- by the module that declares the machine (as the spec check selects its
  -- specs), never by declaration-name prefix: a machine under any namespace runs
  let decls := (Leanto.allMachineDecls env).filter fun d => mods.contains (Leanto.Specs.moduleOf env d)
  let mut failed := false
  let mut inconclusive := false
  for d in decls do
    match env.evalConst Leanto.MachineEntry {} (Leanto.Machine.entryName d) (checkMeta := false) with
    | .ok e =>
      match ← gateMachine env d e notes with
      | .error text =>
        IO.print text
        failed := true
      | .ok proofChecked =>
        let o := e.run proofChecked
        IO.print o.text
        match Leanto.mutantInfo? env d with
        | some info =>
          let (pass, line) := Leanto.mutantVerdict d info o
          IO.print line
          if !pass then failed := true
        | none =>
          if !o.ok && !o.inconclusive then failed := true
          if o.inconclusive then inconclusive := true
    | .error err => IO.eprintln s!"leanto check: {d}: {err}"; failed := true
  return (mods.filter fun m => decls.any (Leanto.Specs.moduleOf env · == m),
    if failed then 1 else if inconclusive then 3 else 0)

/-- An axiom `native_decide` generated, recognised by provenance and shape
(there is no marker in the environment: on this toolchain (Lean 4.36) the
axiom is an ordinary `axiomInfo` named `<decl>._native.native_decide.ax_N_M`
whose type is `@Eq Bool (@Decidable.decide p inst) true`, with no aux
definition left behind). Accepted only when ALL hold:
- `ax` is an axiom declared in one of `machineMods` (the named modules that
  declare a machine), and `<decl>` is a constant declared in that same module;
- its name ends `._native.native_decide.ax_…`;
- its type has exactly the shape above, with `p` and `inst` closed (no free
  variables, metavariables or level parameters);
- `decide p` evaluates to `true` here, by the compiler, which is the claim
  `native_decide` made (so a hand-written axiom of this shape that is false
  is rejected; one that is true adds nothing).
`Lean.ofReduceBool`/`Lean.trustCompiler` are not exempt: they do not occur on
this toolchain. A hand-written `False` axiom of the same name fails the shape. -/
unsafe def isNativeDecideAxiom (env : Environment) (machineMods : Array Name) (ax : Name) : CoreM Bool := do
  let some (.axiomInfo ci) := env.find? ax | return false
  let .str (.str (.str decl "_native") "native_decide") last := ax | return false
  if !last.startsWith "ax_" || decl.isAnonymous then return false
  let m := Leanto.Specs.moduleOf env ax
  if !machineMods.contains m || !env.contains decl || Leanto.Specs.moduleOf env decl != m then
    return false
  let .app (.app (.app (.const ``Eq [_]) (.const ``Bool [])) lhs) (.const ``Bool.true []) :=
    ci.type.consumeMData | return false
  let .app (.app (.const ``Decidable.decide []) p) inst := lhs | return false
  let closed (e : Expr) := !e.hasLooseBVars && !e.hasFVar && !e.hasMVar && !e.hasLevelParam
  if !ci.levelParams.isEmpty || !closed p || !closed inst then return false
  try
    withoutModifyingEnv do
      let aux := `_leanto_native_decide_check
      let decl : DefinitionVal := { name := aux, levelParams := [], type := Expr.const ``Bool [],
                                    value := lhs, hints := .abbrev, safety := .safe, all := [aux] }
      addAndCompile (.defnDecl decl)
      evalConst Bool aux
  catch _ => return false

/-- The `Leanto.Machine` constants whose `Bool` verdict a machine
certificate theorem states: the safety certificate (`certified`, and
the `checkCertificate`/`checkCertificateFast` it wraps), the settle
ranking (`checkSettleCertificate`/`checkSettleCertificateFast`), the
symmetry-quotient certificate (`certifiedBy`, which checks the quotient
machine's certificate), and the liveness certificates (`liveCertified`,
and the `checkLiveCert*` checks it wraps). -/
def certHeads : List Name :=
  [``Leanto.Machine.certified, ``Leanto.Machine.certifiedBy, ``Leanto.Machine.liveCertified,
   ``Leanto.Machine.checkCertificate, ``Leanto.Machine.checkCertificateFast,
   ``Leanto.Machine.checkSettleCertificate, ``Leanto.Machine.checkSettleCertificateFast,
   ``Leanto.Machine.checkLiveCert, ``Leanto.Machine.checkLiveCertFast,
   ``Leanto.Machine.checkLiveCertWith]

/-- Whether `e` is, literally, an application of one of `certHeads`
(`Machine.certified m`, `liveCertified m …`, `checkCertificate …`), or the
`!` (`not`) of one. An expression that merely mentions a certificate check
(`m.certified && decide (…)`, `decide (…) || …`) is not one. -/
partial def isCertCheck (e : Expr) : Bool :=
  match e.consumeMData with
  | .app (.const ``not []) x => isCertCheck x
  | e => match e.getAppFn with
    | .const n _ => certHeads.contains n
    | _ => false

/-- Whether `p` is a machine-certificate statement: `<check> = true` or
`<check> = false` (the negative certificate: the check is rejected,
centrepiece of the liveness fixtures), where `<check>` is `isCertCheck`: a
certificate head applied to its arguments, optionally under `!`. -/
def certEq (p : Expr) : Bool :=
  match p.consumeMData with
  | .app (.app (.app (.const ``Eq [_]) (.const ``Bool [])) lhs) (.const ``Bool.true []) =>
    isCertCheck lhs
  | .app (.app (.app (.const ``Eq [_]) (.const ``Bool [])) lhs) (.const ``Bool.false []) =>
    isCertCheck lhs
  | _ => false

/-- For a `native_decide` axiom (see `isNativeDecideAxiom`): the
declaration it was generated for, and whether the proposition it
decides is a machine-certificate statement (`certEq`). -/
def nativeAxInfo (env : Environment) (ax : Name) : Option (Name × Bool) := do
  let .str (.str (.str decl "_native") "native_decide") last := ax | none
  if !last.startsWith "ax_" || decl.isAnonymous then none else
  let some (.axiomInfo ci) := env.find? ax | none
  let .app (.app (.app (.const ``Eq [_]) (.const ``Bool [])) lhs) (.const ``Bool.true []) :=
    ci.type.consumeMData | none
  let .app (.app (.const ``Decidable.decide []) p) _inst := lhs | none
  return (decl, certEq p)

/-- The theorems of the machine modules that `leanto check` exempts from
the bad-theorems report, by fixpoint over a precisely delimited class.
A theorem `t` in a machine module is exempt when every non-standard
axiom it uses is a validated `native_decide` axiom (`isNativeDecideAxiom`)
and, for each such axiom, the declaration it was generated for is either
`t` itself discharging a machine-certificate statement (`certEq` of the
decided proposition: `<m>.certified = true`, `liveCertified`,
`certifiedBy …`, a `checkCertificate`/`checkSettleCertificate`/
`checkLiveCert*` equation, including `= false`), or an already-exempt
theorem. The base is therefore exactly the certificate theorems (and
`native_decide`s inline in a lifting proof, whose decided proposition
is a certificate equation); the closure adds the lifting theorems built
only from them (a theorem applying `invariant_of_certified`,
`live_of_certified`, `settled_of_certificates`, … to a certificate
theorem). Anything else — an unrelated `native_decide` in a machine
module, `sorryAx`, a forged axiom — still fails. Spec proofs are never
exempted by this: they are judged by their own status in the report. -/
unsafe def exemptTheorems (env : Environment) (machineMods : Array Name) : CoreM NameSet := do
  let mut candidates : Array Name := #[]
  for (n, ci) in env.constants.toList do
    match ci with
    | .thmInfo _ =>
      if !n.isInternalDetail && machineMods.contains (Leanto.Specs.moduleOf env n) then
        candidates := candidates.push n
    | _ => pure ()
  let mut axsOf : Std.HashMap Name (Array Name) := {}
  let mut validated : Std.HashMap Name Bool := {}
  for t in candidates do
    let allAxs ← collectAxioms t
    let axs := allAxs.filter (fun ax => !(Leanto.Specs.standardAxioms.contains ax))
    axsOf := axsOf.insert t axs
    for ax in axs do
      unless validated.contains ax do
        validated := validated.insert ax (← isNativeDecideAxiom env machineMods ax)
  let mut exempt : NameSet := {}
  let mut changed := true
  while changed do
    changed := false
    for t in candidates do
      if exempt.contains t then continue
      let mut ok := true
      for ax in (axsOf.getD t #[]) do
        match nativeAxInfo env ax, validated.getD ax false with
        | some (d, isCert), true =>
          if !(exempt.contains d || (d == t && isCert)) then
            ok := false
            break
        | _, _ =>
          ok := false
          break
      if ok then
        exempt := exempt.insert t
        changed := true
  return exempt

/-- The Spec↔Proof check over `mods`, in the already imported `env`.
Machine interactions, both narrow: a bad theorem in a machine module is
exempt only when it is a machine-certificate theorem or a lifting
theorem built only from them (`exemptTheorems`) — `sorryAx`, any other
axiom, and any unrelated `native_decide` still fail; and when machines
ran (`machineMods` non-empty) and the named modules hold no specs at
all, there is no spec report to print, but any bad theorems that remain
are printed and fail the check. A spec proof using non-standard axioms
still fails on the spec's own status (reported as `proved by
native_decide (compiler-trusted)` when that is all it uses). A named
module holding neither a machine nor a spec (nor a proof of one) is
named in a note on stderr; the exit code is unchanged.
Everything else is judged exactly as the spec check always did. -/
unsafe def checkSpecsIn (mods : Array Name) (env : Environment) (machineMods : Array Name) : IO UInt32 := do
  let r ← runCore env (Leanto.Specs.check mods.contains mods.contains)
  let exempt ← if machineMods.isEmpty then pure {} else runCore env (exemptTheorems env machineMods)
  let mut bad := #[]
  for (n, axs) in r.badTheorems do
    unless exempt.contains n do bad := bad.push (n, axs)
  let r := { r with badTheorems := bad }
  -- a named module that checked nothing (no machine, no spec, no proof of
  -- one) is named on stderr, never a silent success; the exit code is as
  -- it was (0 when nothing failed)
  let touched := machineMods ++ r.specs.map (·.module) ++
    r.specs.filterMap (fun s => s.proof.map (Leanto.Specs.moduleOf env))
  for m in mods do
    unless touched.contains m do
      IO.eprintln s!"leanto check: note: {m}: no @[leanto_machine] and no specs in this module (nothing checked)"
  if !machineMods.isEmpty && r.specs.isEmpty then
    for (n, axs) in bad do
      IO.print s!"{n}: depends on {if axs.contains `sorryAx then "sorryAx" else s!"non-standard axioms: {axs.toList}"}\n"
    return if bad.isEmpty then 0 else 1
  IO.print r.render
  return if r.ok then 0 else 1

/-- `leanto check <Module|Dir>...`: run the `@[leanto_machine]` machines
in the named modules, then the Spec↔Proof check over the same arguments
— both, always (a machine under e.g. `Specs/` must never silently stop
the spec check), importing the modules once at the spec check's trust
level. Exit 1 if either part fails, else 3 if a machine was
inconclusive at the bound; 2 is reserved for usage errors. -/
unsafe def checkCmd (args : List String) : IO UInt32 := do
  if args.isEmpty then IO.eprintln usage; return 2
  let root? ← rootRef.get
  let mods ← args.toArray.flatMapM (expandModule (root?.getD "."))
  let (sysroot, sp) ← Leanto.Host.setup root?
  initSearchPath sysroot sp
  enableInitializersExecution
  -- the machines' compiled code (if built), loaded before the import runs its initializers
  refreshBuild sysroot mods
  Leanto.Compiled.prepare sysroot mods
  let env0 ← importModules (mods.map ({ module := · })) {} (trustLevel := trustLevel) (loadExts := true)
  -- A machine's proved symmetry may live in a module that imports the
  -- machine's (so it is not among the named modules): if such a name
  -- is not in the environment yet, import the built module it lives
  -- in as well, so `runMachines` can validate it. Only the named
  -- modules' machines run and are spec-checked, as before.
  let mut proofs : Array Name := #[]
  for d in (Leanto.allMachineDecls env0).filter (fun d => mods.contains (Leanto.Specs.moduleOf env0 d)) do
    if let .ok e := env0.evalConst Leanto.MachineEntry {} (Leanto.Machine.entryName d) (checkMeta := false) then
      if let some p := e.symmetryProof then proofs := proofs.push p.toName
  let (env, notes) ← importProofModules env0 mods proofs
  let nMachines := ((Leanto.allMachineDecls env).filter fun d =>
    mods.contains (Leanto.Specs.moduleOf env d)).size
  let (machineMods, machineCode) ← runMachines mods env notes
  let specCode ← checkSpecsIn mods env machineMods
  -- the final line says what was and was not run: machines are run only
  -- in the named modules, never discovered ones (`leanto machines check`)
  let modList := ", ".intercalate (mods.toList.map toString)
  -- on stderr: stdout is exactly the machine/spec report (the machine
  -- tests diff it against Lean's own run of the same checks)
  if nMachines == 0 then
    IO.eprintln s!"leanto check: checked the specs/proofs of {modList}; no machines in those modules were run (machines in other modules, e.g. <Model>/Machine.lean under the convention, are not run here: `leanto machines check` discovers them)"
  else
    IO.eprintln s!"leanto check: checked the specs/proofs of {modList} and ran {nMachines} machine(s) in those modules; machines in other modules are not run here (`leanto machines check` discovers them)"
  -- a failure (1) outranks inconclusive (3); usage errors exit 2 before this
  return if machineCode == 1 || specCode == 1 then 1 else max machineCode specCode

unsafe def summary (args : List String) : IO UInt32 := do
  let some (env, r) ← specReport args | return 2
  IO.print (← runCore env (Leanto.Summary.render r).run')
  return 0

/-- `leanto review <Module|Dir>... [--format text|markdown|json] [--lean]`:
every spec of the modules in English, next to the proof status of
`leanto check`. Rendering never changes the exit status: 0 on success, 2 on
a usage error. -/
unsafe def review (args : List String) : IO UInt32 := do
  let mut mods : Array String := #[]
  let mut format := "text"
  let mut withLean := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--format" :: f :: tl => format := f; rest := tl
    | "--lean" :: tl => withLean := true; rest := tl
    | a :: tl =>
      if a.startsWith "--" then
        IO.eprintln s!"leanto review: unknown option {a}"; IO.eprintln usage; return 2
      mods := mods.push a; rest := tl
    | [] => pure ()
  unless ["text", "markdown", "json"].contains format do
    IO.eprintln s!"leanto review: unknown format {format} (text, markdown or json)"; return 2
  let some (env, r) ← specReport mods.toList | return 2
  let es ← runCore env (Leanto.Review.entries (Leanto.Review.vocabOf env) r).run'
  IO.print <| match format with
    | "markdown" => Leanto.Review.renderMarkdown es
    | "json" => Leanto.Review.renderJson es
    | _ => Leanto.Review.renderText es withLean
  return 0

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
  | [] => do IO.eprintln usage; return 2
  | ["--help"] => do IO.println usage; return 0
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
    refreshBuild sysroot #[mod]
    enableInitializersExecution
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
            | none => do
              refreshBuild sysroot #[mod]
              enableInitializersExecution
              importModules #[{ module := mod }, { module := `Leanto.Workflow }] {} (trustLevel := 1024) (loadExts := true)
          envs := envs.insert mod env
          match ← replayFn env wf with
          | .ok f => fns := fns.insert wf f; pure f
          | .error e => IO.eprintln s!"{label}: {e}"; return 2
      -- `--workflow` overrides the trace's field ): replay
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

/-! ## Running a Lean program (`leanto eval`): timeouts and honest deaths -/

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
  let script := "exec " ++ " ".intercalate (cmd.map Leanto.Cli.Scaffold.shQuote) ++
    s!" >{Leanto.Cli.Scaffold.shQuote outFile.toString} 2>{Leanto.Cli.Scaffold.shQuote errFile.toString}"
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
unsafe def evalDerivations (mod : Name) : IO (Array String) := do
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

unsafe def run : List String → IO UInt32
  -- `machines` is dispatched in `main` (like `models`/`model`), not here
  | ["--help"] => do IO.println usage; return 0
  | ["list", mod] => do
    let env ← loadEnv mod.toName
    for n in Leanto.exportedDecls env do
      IO.println n
    return 0
  | "init" :: rest => Leanto.Cli.Scaffold.main rest
  | "check" :: rest => checkCmd rest
  | "summary" :: rest => summary rest
  | "review" :: rest => review rest
  | "eval" :: rest => eval rest
  | "explore" :: rest => explore rest
  | "replay" :: rest => unsafe replay rest
  | "schema" :: "diff" :: rest => Leanto.Cli.SchemaCmd.diffCmd rest
  | "api" :: rest => Leanto.Cli.SchemaCmd.apiCmd rest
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
unsafe def main (gen models machines : List String → IO UInt32) (args : List String) : IO UInt32 := do
  enableInitializersExecution
  match args with
  | ["--version"] =>
    IO.println s!"leanto {Leanto.Host.version} (Lean {Lean.versionString})"; return 0
  | "--root" :: dir :: rest => rootRef.set (some dir); main gen models machines rest
  | "gen" :: _ => gen args
  | "models" :: _ | "model" :: _ => models args
  | "machines" :: _ => machines args
  | _ => run args

end Leanto.Cli
