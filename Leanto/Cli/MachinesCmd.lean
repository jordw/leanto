import Lean
import Leanto.Cli.Main
import Leanto.Cli.ModelsCmd
import Leanto.Machine.Compiled

/-!
# The machines convention: `leanto machines check`

A machine module lives beside the model it checks (`<Model>/Machine.lean`,
discovered like `Api.lean` finds models, reusing `Leanto.Cli.ModelsCmd`'s
discovery) or, for one combining models, at `Machines/<Name>/Machine.lean`.
`leanto machines check` discovers those modules, runs their
`@[leanto_machine]`/`@[leanto_mutant]` machines (routine tier by default;
`--tier extended` includes routine), optionally filtered to named
machines/modules, `N` at a time in child processes (each search holds its
visited set, so the default job count is capped; see `defaultJobs`).

`leanto.toml` holds only defaults for this command: under `[defaults]`
(or `[machines]`), `tier = "routine"|"extended"` and `jobs = N`. Command
line flags override them. Exit codes are `leanto check`'s: 0 pass
(a mutant failing exactly as expected passes), 1 fail, 3 inconclusive
at the bound, 2 usage errors. `leanto check <Module>` is unchanged apart
from honouring `@[leanto_mutant]` (and now including mutant-only decls).

The child entry point (`machines --run-one <Module> <Decl>`) is internal:
it runs one machine and prints its outcome plus a tab-separated result
line the parent parses. It is not part of the documented interface.
-/
namespace Leanto.Cli.MachinesCmd

open Lean System

def usage : String :=
  "usage: leanto machines check [--tier routine|extended] [--jobs N] [--json] [Machine...]\n" ++
  "  run the discovered machines (routine tier by default; extended includes\n" ++
  "  routine), N machines in parallel (default: from the machine's cores,\n" ++
  "  capped; mind memory: each search holds its visited set). [Machine...] are\n" ++
  "  module names (Model.Machine, Machines.<Name>.Machine), model folder names\n" ++
  "  or machine declaration names. leanto.toml [defaults] may set tier/jobs.\n" ++
  "  Per machine: states, transitions, time and verdict; mutants print the\n" ++
  "  expected failure seen. --json: one object in place of the text, with each\n" ++
  "  machine's verdict, counts, failed property and trace. Exit 0/1/3 as `leanto check`, 2 on usage errors."

def resultTag : String := "leantoMachinesResult"

structure Defaults where
  tier : String := ""
  jobs : Nat := 0

/-- `tier = "…"` / `jobs = N` under `[defaults]` or `[machines]` in
leanto.toml text. Other keys and sections are the models parser's
business; this only reads the defaults. -/
def parseDefaults (text : String) : Defaults := Id.run do
  let mut d : Defaults := {}
  let mut sect := ""
  for raw in text.splitOn "\n" do
    let line := (Leanto.Toml.stripComment raw).trimAscii.toString
    if line.startsWith "[" && line.endsWith "]" && line.length > 2 then
      sect := ((line.drop 1).dropEnd 1).toString.trimAscii.toString
    else if sect == "defaults" || sect == "machines" then
      let parts := line.splitOn "="
      if parts.length ≥ 2 then
        let key := (parts.headD "").trimAscii.toString
        let val := ("=".intercalate parts.tail).trimAscii.toString
        if key == "tier" then
          d := { d with tier := val.replace "\"" "" }
        else if key == "jobs" then
          match (val.replace "\"" "").toNat? with
          | some n => d := { d with jobs := n }
          | none => pure ()
  return d

def readFile? (p : FilePath) : IO (Option String) := do
  try return some (← IO.FS.readFile p)
  catch _ => return none

def loadDefaults (root : FilePath) : IO Defaults := do
  match ← readFile? (root / "leanto.toml") with
  | some text => return parseDefaults text
  | none => return {}

/-- The total worker budget: `LEANTO_THREADS` in the environment if it
parses positive (the same reading `Leanto.MachineChunks.parWorkers`
uses in a child), else the `/proc/cpuinfo` processor count, else 8.
`--jobs` machines each get `budget / jobs` workers (at least 1), so
jobs × workers never oversubscribes the machine by construction. -/
def coreBudget : IO Nat := do
  match (← IO.getEnv "LEANTO_THREADS").bind Leanto.parParseNat with
  | some n => if n > 0 then return n
  | none => pure ()
  match ← readFile? "/proc/cpuinfo" with
  | some text =>
    let c := (text.splitOn "\n").countP (·.startsWith "processor")
    if c > 0 then return c
  | none => pure ()
  return 8

/-- The default job count: the budget, capped at 4 (each running search
holds its visited set in memory). Reading `/proc/cpuinfo` is Linux's
way; elsewhere, and if that fails, 2. -/
def defaultJobs : IO Nat := do
  if let some n := (← IO.getEnv "LEANTO_MACHINES_JOBS").bind String.toNat? then
    if n > 0 then return n
  let b ← coreBudget
  return if b > 0 then max 1 (min b 4) else 2

/-! ## Discovery -/

/-- The discovered machine modules: `<Model>.Machine` for every model
folder (an `Api.lean` folder, as `leanto models` discovers it) holding a
`Machine.lean`, plus `Machines.<Name>.Machine` for every
`Machines/<Name>/Machine.lean`. Sorted, deduplicated module names. -/
def discoverModules (root : FilePath) : IO (List String) := do
  let mut out : List String := []
  for m in ← Leanto.Cli.ModelsCmd.discover root do
    if ← (m.dir / "Machine.lean").pathExists then
      out := out ++ [m.name ++ ".Machine"]
  let md := root / "Machines"
  if ← md.isDir then
    let entries ← try pure (← md.readDir) catch _ => pure #[]
    for e in entries.qsort (fun a b => a.path.fileName.getD "" < b.path.fileName.getD "") do
      let name := e.path.fileName.getD ""
      if name.startsWith "." || name.isEmpty then continue
      unless ← e.path.isDir do continue
      if ← (e.path / "Machine.lean").pathExists then
        out := out ++ ["Machines." ++ name ++ ".Machine"]
  return (out.eraseDups).mergeSort (· < ·)

/-! ## One machine in a child process (`--run-one`, internal) -/

def formatSecs (nanos : Nat) : String :=
  let ms := nanos / 1000000
  let frac := toString (ms % 1000)
  let frac := if frac.length == 1 then "00" ++ frac else if frac.length == 2 then "0" ++ frac else frac
  s!"{ms / 1000}.{frac}s"

/-- Run one machine: print its outcome text, then the result line.
Exit 0 (pass; a mutant that matched still prints its FAIL text), 3
inconclusive, 1 otherwise. -/
unsafe def runOne (mod decl : String) : IO UInt32 := do
  let root? ← Leanto.Cli.rootRef.get
  let (sysroot, sp) ← Leanto.Host.setup root?
  initSearchPath sysroot sp
  enableInitializersExecution
  Leanto.Compiled.prepare sysroot #[mod.toName]
  let env0 ← importModules #[{ module := mod.toName }] {} (trustLevel := Leanto.Cli.trustLevel) (loadExts := true)
  -- as `leanto check`: a proved symmetry may live in a module that imports the machine's
  let proofs : Array Name := match env0.evalConst Leanto.MachineEntry {} (Leanto.Machine.entryName decl.toName) (checkMeta := false) with
    | .ok e => match e.symmetryProof with | some p => #[p.toName] | none => #[]
    | .error _ => #[]
  let (env, notes) ← Leanto.Cli.importProofModules env0 #[mod.toName] proofs
  match env.evalConst Leanto.MachineEntry {} (Leanto.Machine.entryName decl.toName) (checkMeta := false) with
  | .error err =>
    IO.eprintln s!"leanto machines: {decl}: {err}"
    IO.println s!"{resultTag}\t{decl}\tfalse\tfalse\t0\t0\tinternal\t\t\t0\t"
    return 1
  | .ok e =>
    let t0 ← IO.monoNanosNow
    let o ← match ← Leanto.Cli.gateMachine env decl.toName e notes with
      | .error text => pure ({ ok := false, failureKind := "refused", text := text } : Leanto.Machine.Outcome)
      | .ok proofChecked => pure (e.run proofChecked)
    let t1 ← IO.monoNanosNow
    IO.print o.text
    IO.println s!"{resultTag}\t{decl}\t{o.ok}\t{o.inconclusive}\t{o.states}\t{o.transitions}\t{o.failureKind}\t{o.failureProp}\t{o.symmetry}\t{t1 - t0}\t{",".intercalate o.vacuousAllowed}"
    return if o.ok then 0 else if o.inconclusive then 3 else 1

/-! ## The parent: discovery, tier filter, parallel children -/

structure Job where
  decl : String
  module : String
  tier : String
  mutant : Option MutantInfo

structure JobResult where
  job : Job
  ok : Bool := false
  inconclusive : Bool := false
  states : Nat := 0
  transitions : Nat := 0
  failureKind : String := ""
  failureProp : String := ""
  symmetry : String := ""
  text : String := ""
  errText : String := ""
  ms : Nat := 0
  vacuousAllowed : List String := []
  foundResult : Bool := false

/-- Parse the child's last result line (tab-separated; `symmetry` may
contain spaces but no tabs). -/
def parseResult (job : Job) (stdout errText : String) (ms : Nat) : JobResult := Id.run do
  let lines := stdout.splitOn "\n"
  match lines.reverse.find? (·.startsWith resultTag) with
  | none => return { job, text := stdout, errText, ms, failureKind := "internal" }
  | some line =>
    let f := line.splitOn "\t"
    let g (i : Nat) : String := (f[i]?).getD ""
    let text := String.join ((lines.takeWhile (fun l => !l.startsWith resultTag)).map (· ++ "\n"))
    return { job, ok := g 2 == "true", inconclusive := g 3 == "true",
             states := (g 4).toNat?.getD 0, transitions := (g 5).toNat?.getD 0,
             failureKind := g 6, failureProp := g 7, symmetry := g 8,
             vacuousAllowed := ((g 10).splitOn ",").filter (· != ""),
             text, errText, ms, foundResult := true }

def jobOutcome (r : JobResult) : Machine.Outcome :=
  { ok := r.ok, inconclusive := r.inconclusive, failureKind := r.failureKind,
    failureProp := r.failureProp, symmetry := r.symmetry, text := r.text }

/-- A running child, through its wait/poll actions (the `Child` type
is parametric in its stdio config, which `spawn` fixes). -/
structure Running where
  job : Job
  outF : FilePath
  errF : FilePath
  t0 : Nat
  poll : IO (Option UInt32)
  done : IO UInt32

/-- Spawn one child for `job`, output to temp files (as `leanto eval`'s
runner does, so a full pipe cannot deadlock the poll). -/
def spawnJob (exe : String) (root : FilePath) (threads : Nat) (job : Job) : IO Running := do
  let (_, outFile) ← IO.FS.createTempFile
  let (_, errFile) ← IO.FS.createTempFile
  let cmd := [exe, "--root", root.toString, "machines", "--run-one", job.module, job.decl]
  let script := "exec " ++ " ".intercalate (cmd.map Leanto.Cli.Scaffold.shQuote) ++
    s!" >{Leanto.Cli.Scaffold.shQuote outFile.toString} 2>{Leanto.Cli.Scaffold.shQuote errFile.toString}"
  let child ← IO.Process.spawn { cmd := "sh", args := #["-c", script], env := #[("LEANTO_THREADS", some (toString (max threads 1)))] }
  return { job, outF := outFile, errF := errFile, t0 := ← IO.monoNanosNow,
           poll := child.tryWait, done := child.wait }

/-- Run all `jobs` with at most `parallel` children at once; results in
job order. -/
partial def runJobs (exe : String) (root : FilePath) (parallel threads : Nat) (jobs : List Job) :
    IO (List JobResult) := do
  let mut pending := jobs
  let mut running : List Running := []
  let mut done : Std.HashMap String JobResult := {}
  while !pending.isEmpty || !running.isEmpty do
    while pending.length > 0 && running.length < max parallel 1 do
      match pending with
      | job :: rest =>
        pending := rest
        running := running ++ [← spawnJob exe root threads job]
      | [] => break
    let mut still : List Running := []
    let mut progressed := false
    for r in running do
      match ← r.poll with
      | some _ =>
        progressed := true
        let t1 ← IO.monoNanosNow
        let stdout ← (readFile? r.outF).map (·.getD "")
        let errText ← (readFile? r.errF).map (·.getD "")
        try IO.FS.removeFile r.outF catch _ => pure ()
        try IO.FS.removeFile r.errF catch _ => pure ()
        done := done.insert r.job.decl (parseResult r.job stdout errText ((t1 - r.t0) / 1000000))
      | none => still := still ++ [r]
    running := still
    if running.isEmpty && pending.isEmpty then break
    unless progressed do IO.sleep 50
  return jobs.filterMap fun j => done[j.decl]?

/-- The verdict for one finished job: passes?, and its report line. -/
def verdictLine (r : JobResult) : Bool × String := Id.run do
  let o := jobOutcome r
  let t := formatSecs (r.ms * 1000000)
  let counts := s!"{r.states} states, {r.transitions} transitions, {t}"
  match r.job.mutant with
  | some info =>
    let (pass, line) := mutantVerdict r.job.decl.toName info o
    (pass, s!"{r.job.decl}: {if pass then "OK" else "FAIL"} ({r.job.tier}): {counts} — {line.trimAscii.toString}")
  | none =>
    let allowed := if r.vacuousAllowed.isEmpty then "" else s!"; vacuous allowed: {", ".intercalate r.vacuousAllowed}"
    if r.ok then (true, s!"{r.job.decl}: OK ({r.job.tier}{allowed}): {counts}")
    else if r.inconclusive then (false, s!"{r.job.decl}: INCONCLUSIVE (bound) ({r.job.tier}): {counts}")
    else (false, s!"{r.job.decl}: FAIL ({r.job.tier}): {counts} — {describeFailure o}")

/-- What the machines of this run came to: for `--json`. -/
initialize outcomes : IO.Ref (Array Json) ← IO.mkRef #[]

/-- A machine's outcome. `trace` is the run that shows the failure, as Lean's JSON of it, and `text` the same for people. -/
def JobResult.json (r : JobResult) (pass : Bool) : Json :=
  let trace := (r.text.splitOn "\n").findSome? fun l =>
    ["shortest counterexample: ", "lasso counterexample: ", "shortest trace to the stuck state: "].findSome? fun p =>
      if l.startsWith p then (Json.parse (l.drop p.length).toString).toOption else none
  let verdict := if r.ok then "pass" else if r.inconclusive then "inconclusive" else "fail"
  Json.mkObj <| [("machine", .str r.job.decl), ("module", .str r.job.module), ("tier", .str r.job.tier), ("ok", toJson pass), ("verdict", .str verdict),
      ("states", toJson r.states), ("transitions", toJson r.transitions), ("ms", toJson r.ms)] ++
    (match r.job.mutant with | some i => [("mutantOf", .str i.ofName), ("expectedFailure", .str i.fails)] | none => []) ++
    (if r.ok then [] else [("failure", Json.mkObj [("kind", .str (if r.inconclusive then "bound" else r.failureKind)), ("property", .str r.failureProp)]), ("text", .str (r.text ++ r.errText))]) ++
    (match trace with | some t => [("trace", t)] | none => []) ++
    (if r.vacuousAllowed.isEmpty then [] else [("vacuousAllowed", toJson r.vacuousAllowed)])

/-- Does positional `arg` select machine `decl` (in `module`)? -/
def selectsMachine (arg decl module : String) : Bool :=
  arg == module || arg == decl || decl.endsWith ("." ++ arg) || module.endsWith ("." ++ arg)

/-- `leanto machines check [--tier …] [--jobs N] [Machine...]` -/
unsafe def runCheck (args : List String) : IO UInt32 := do
  let mut tierOpt : Option String := none
  let mut jobsOpt : Option Nat := none
  let mut positional : List String := []
  let mut i := 0
  let a := args.toArray
  let mut badUsage : Option String := none
  while i < a.size do
    match a[i]! with
    | "--help" | "-h" => IO.println usage; return 0
    | "--tier" =>
      if i + 1 < a.size && (a[i+1]! == "routine" || a[i+1]! == "extended") then
        tierOpt := some a[i+1]!; i := i + 2
      else badUsage := some "--tier wants routine or extended"; i := i + 1
    | "--jobs" =>
      match (a[i+1]?.bind String.toNat?) with
      | some n => jobsOpt := some n; i := i + 2
      | none => badUsage := some "--jobs wants a number"; i := i + 1
    | s =>
      if s.startsWith "--" then badUsage := some s!"unknown option {s}"; i := i + 1
      else positional := positional ++ [s]; i := i + 1
  match badUsage with
  | some e => IO.eprintln s!"leanto machines check: {e}\n{usage}"; return 2
  | none => pure ()
  let root ← match ← Leanto.Cli.ModelsCmd.rootAbs with
    | .error e => IO.eprintln e; return 2
    | .ok r => pure r
  let defaults ← loadDefaults root
  let tierWanted := tierOpt.or (if defaults.tier.isEmpty then none else some defaults.tier) |>.getD "routine"
  unless tierWanted == "routine" || tierWanted == "extended" do
    IO.eprintln s!"leanto machines check: --tier {tierWanted}: want routine or extended"; return 2
  let parallel ← match jobsOpt, defaults.jobs with
    | some n, _ => pure (max n 1)
    | none, n => if n > 0 then pure n else defaultJobs
  let budget ← coreBudget
  let threadsPer := max 1 (budget / max parallel 1)
  let discovered ← discoverModules root
  -- Positional args as modules (expanding folders), else as machine
  -- name filters over the discovered modules.
  let mut mods : List String := discovered
  let mut declFilters : List String := []
  unless positional.isEmpty do
    let mut expanded : List String := []
    let mut names : List String := []
    for arg in positional do
      let ms ← try Leanto.Cli.expandModule root arg catch _ => pure #[]
      if ms.isEmpty then names := names ++ [arg]
      else expanded := expanded ++ ms.toList.map toString
    declFilters := names
    if !expanded.isEmpty then mods := expanded.eraseDups
    else if discovered.isEmpty then
      IO.eprintln s!"leanto machines check: {", ".intercalate names}: no module here, and no machines are discovered in {root}: name the module that has it too, as in `machines check <Module> {names.headD "<name>"}`"
      return 1
  if mods.isEmpty then
    IO.eprintln s!"leanto machines check: no machines discovered in {root} (want <Model>/Machine.lean or Machines/<Name>/Machine.lean)"
    return 1
  -- Build the machine modules first (a stale or missing .olean must not
  -- be checked as if current), naming the exact lakefile line when no
  -- library covers a discovered module: a project initialized before
  -- the glob stanza has `roots = [...Api, ...Proof, ...Spec]` on its
  -- model library, under which `<Model>.Machine` is no Lake target.
  if (← (root / "lakefile.toml").pathExists) then
    let libs ← Leanto.Cli.ModelsCmd.lakeLibs root
    let bad := Leanto.Cli.ModelsCmd.uncovered libs mods
    unless bad.isEmpty do
      for mod in bad do
        let pre := (mod.splitOn ".").headD mod
        if libs.any (·.name == pre) then
          IO.eprintln s!"leanto machines check: no [[lean_lib]] in {root}/lakefile.toml covers {mod}: add \"{mod}\" to the roots of [[lean_lib]] name = \"{pre}\", or replace its roots line with exactly:\nglobs = [\"{pre}.+\"]"
        else if mod.startsWith "Machines." then
          IO.eprintln s!"leanto machines check: no [[lean_lib]] in {root}/lakefile.toml covers {mod}: add exactly:\n[[lean_lib]]\nname = \"Machines\"\nglobs = [\"Machines.+\"]"
        else
          IO.eprintln s!"leanto machines check: no [[lean_lib]] in {root}/lakefile.toml covers {mod}: add exactly:\n[[lean_lib]]\nname = \"{pre}\"\nglobs = [\"{pre}.+\"]"
      return 1
    let (code, out, err) ← Leanto.Cli.ModelsCmd.runCmd (["lake", "build"] ++ mods) root
    unless code == 0 do
      Leanto.Cli.ModelsCmd.showRun out err
      IO.eprintln s!"leanto machines check: lake build {", ".intercalate mods} failed (exit {code}); fix the build, then rerun"
      return 1
  let modNames := mods.toArray.map String.toName
  let (sysroot, sp) ← Leanto.Host.setup (some root)
  initSearchPath sysroot sp
  enableInitializersExecution
  -- the current source, not the last build's: a machine edited since must fail now
  Leanto.Cli.refreshBuild sysroot modNames
  Leanto.Compiled.prepare sysroot modNames
  let env ← try
      importModules (modNames.map ({ module := · })) {} (trustLevel := Leanto.Cli.trustLevel) (loadExts := true)
    catch e =>
      IO.eprintln s!"leanto machines check: {e}"; return 1
  let mut selJobs : List Job := []
  for d in Leanto.allMachineDecls env do
    let module := (Leanto.Specs.moduleOf env d).toString
    unless mods.contains module do continue
    unless declFilters.isEmpty || declFilters.any (fun arg => selectsMachine arg d.toString module) do continue
    let tier := Leanto.tierOf env d
    if tierWanted == "routine" && tier == "extended" then continue
    selJobs := selJobs ++ [⟨d.toString, module, tier, Leanto.mutantInfo? env d⟩]
  if selJobs.isEmpty then
    IO.eprintln ("leanto machines check: no machine(s) selected (modules: " ++ ", ".intercalate mods ++ ")")
    return 1
  let exe := (← IO.appPath).toString
  let t0 ← IO.monoNanosNow
  let results ← runJobs exe root parallel threadsPer selJobs
  let t1 ← IO.monoNanosNow
  let mut failed := false
  let mut inconclusive := false
  for r in results do
    let (pass, line) := verdictLine r
    IO.println line
    outcomes.modify (·.push (r.json pass))
    unless r.foundResult do
      IO.eprintln s!"leanto machines: {r.job.decl}: no result from the child process (exit lost): {r.errText.trimAscii.toString}"
    for l in r.errText.splitOn "\n" do
      unless l.isEmpty do IO.eprintln l
    if r.foundResult then IO.print (if pass && r.job.mutant.isSome then expectedText r.job.decl r.text else r.text)
    match r.job.mutant with
    | some _ =>
      unless pass do failed := true
    | none =>
      if r.ok then pure ()
      else if r.inconclusive then inconclusive := true
      else failed := true
  let nExt := results.filter (·.job.tier == "extended") |>.length
  let nMut := results.filter (·.job.mutant.isSome) |>.length
  let sym := results.filter (fun r => !r.symmetry.isEmpty)
  IO.println s!"leanto machines check: {results.length} machine(s) ({results.length - nExt} routine, {nExt} extended; tier {tierWanted}), {nMut} mutant(s), {max parallel 1} job(s) requested × {threadsPer} worker(s) each (LEANTO_THREADS budget {budget}), {formatSecs (t1 - t0)}"
  IO.println "results hold only within each machine's stated bounds (bounded model: inputs from the machine's list only; certificates re-checked, searches not proved)"
  if sym.isEmpty then
    IO.println "symmetry: no machine used a symmetry reduction"
  else
    for r in sym do
      if r.symmetry.startsWith "proved:" then
        IO.println s!"symmetry: {r.job.decl}: {r.symmetry} (validated by the CLI: the named theorem has type exactly `IsSymmetryOn Good canon` with standard axioms only, so the runtime audit was skipped)"
      else
        IO.println s!"symmetry: {r.job.decl}: {r.symmetry} (proved only where a theorem in the tree discharges `IsSymmetry`/`certifiedBy`; otherwise audited at run time on the visited states)"
  if tierWanted == "extended" then
    IO.println "leanto machines check: ran the routine and extended tiers (within each machine's stated bounds); specs/proofs, schemas and generated code were NOT checked here (`leanto models check` / `leanto check` do that)"
  else
    IO.println "leanto machines check: ran the routine tier only; extended-tier machines (if any) were NOT run (rerun with --tier extended to include them), and specs/proofs, schemas and generated code were NOT checked here (`leanto models check` / `leanto check` do that)"
  return if failed then 1 else if inconclusive then 3 else 0

unsafe def main : List String → IO UInt32
  | "machines" :: "check" :: rest =>
    if rest.contains "--json" then Report.asJson (runCheck (rest.filter (· != "--json"))) do return [("machines", .arr (← outcomes.get))]
    else runCheck rest
  | "machines" :: "--run-one" :: mod :: decl :: [] => runOne mod decl
  | "machines" :: "--help" :: _ => do IO.println usage; return 0
  | _ => do IO.eprintln usage; return 2

end Leanto.Cli.MachinesCmd
