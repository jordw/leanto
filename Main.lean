import Lean
import Leanto
import Examples.Explore.PaxosMutant
import Examples.Explore.Raft

open Lean

def usage : String :=
  "usage: leanto [--root <dir>] <command>            <dir>: the host Lean project (default: .)
       leanto --version
       leanto list <Module>                       list declarations tagged @[leanto]
       leanto dump-lcnf <Module> [--stage stored|fresh|early] [Decl...]
                                                  print LCNF of @[leanto] defs (and extra decls)
       leanto dump-ir <Module>                    print Core IR as JSON
       leanto gen <Module> --to ts|rb|py|java --out <dir>
                                                  generate TypeScript, Ruby, Python or Java into <dir>
       leanto gen <Module> --to ts --out <dir> [--ts-imports ts|js|bare] [--no-codecs]
                                                  import specifiers ending in .ts (default), .js
                                                  (tsc emit, node16/nodenext) or bare (bundlers);
                                                  --no-codecs skips the <Module>.codec.ts JSON codecs
       leanto gen <Module> --to go --out <dir> [--module <path>]
                                                  generate a Go module (default path leanto.gen)
       leanto gen <Module> --to rs --out <dir>    generate a Rust crate into <dir>
       leanto explore <model> [bounds] <query>    explore an example model (leanto explore list)
       leanto check <Module|Dir>...               every Spec.* has a proof without sorry or extra axioms
       leanto summary <Module|Dir>...             Markdown summary of the specs, for a PR description"

/-- Import `mod` with environment extensions loaded: without `loadExts`, matcher
info, instances and other extension state are missing, and the LCNF passes
silently do less (e.g. `match_1` is not inlined into `cases`). -/
initialize rootRef : IO.Ref (Option System.FilePath) ← IO.mkRef none

def loadEnv (mod : Name) : IO Environment := do
  let (sysroot, sp) ← Leanto.Host.setup (← rootRef.get)
  initSearchPath sysroot sp
  importModules #[{ module := mod }] {} (trustLevel := 1024) (loadExts := true)

def runCore (env : Environment) (x : CoreM α) : IO α := do
  let (a, _) ← x.toIO { fileName := "<leanto>", fileMap := default } { env }
  return a

def dumpLcnf (mod : Name) (args : List String) : IO UInt32 := do
  let (stage, names) := match args with
    | "--stage" :: s :: rest => (Leanto.Lcnf.Stage.ofString? s, rest)
    | rest => (some .early, rest)
  let some stage := stage | IO.eprintln usage; return 2
  let env ← loadEnv mod
  runCore env <| Leanto.Lcnf.dump stage (names.toArray.map String.toName)
  return 0

/-- Lower everything reachable from the `@[leanto]` decls of `mod`; print errors. -/
def lowerModule (mod : Name) : IO (Option (Array Leanto.IR.Module)) := do
  let env ← loadEnv mod
  let (mods, errors) ← runCore env Leanto.Lower.lowerAll
  for e in errors do IO.eprintln e.render
  return if errors.isEmpty then some mods else none

def dumpIr (mod : Name) : IO UInt32 := do
  let some mods ← lowerModule mod | return 1
  IO.println (Lean.toJson mods).pretty
  return 0

def gen (mod : Name) (lang : String) (out : System.FilePath) (goModule := "leanto.gen")
    (tsImports : Leanto.Backend.TSImports.ImportStyle := .ts) (tsCodecs := true) : IO UInt32 := do
  let some mods ← lowerModule mod | return 1
  let files := match lang with
    | "rb" => Leanto.Backend.Ruby.generate mods
    | "rs" => Leanto.Backend.Rust.generate mod mods
    | "py" => Leanto.Backend.Python.generate mods
    | "go" => Leanto.Backend.Go.generate mods goModule
    | "java" => Leanto.Backend.Java.generate mods
    | _ => Leanto.Backend.TSCodec.generate mods tsImports tsCodecs
  -- `.leanto-files` in `out` lists what the previous run wrote: files it
  -- listed that this run does not write are stale and removed. Files leanto
  -- did not write are never touched.
  let manifest := out / manifestName
  let old ← if ← manifest.pathExists then IO.FS.lines manifest else pure #[]
  let paths := files.map (·.1)
  for p in old do
    if p.isEmpty || paths.contains p || !safeRelative p then continue
    let file := out / p
    if ← file.pathExists then
      IO.FS.removeFile file
      IO.println s!"removed {file}"
  for (path, contents) in files do
    let file := out / path
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.FS.writeFile file contents
    IO.println s!"wrote {file}"
  IO.FS.writeFile manifest <| String.join <|
    (paths.qsort (· < ·)).toList.map (· ++ "\n")
  return 0
where
  manifestName := ".leanto-files"
  /-- A path inside `out`: relative, no `..` (the manifest is a file in the
  user's tree, so do not trust it to stay inside `out`). -/
  safeRelative (p : String) : Bool :=
    !p.startsWith "/" && !(p.splitOn "/").contains ".."

/-! ## `leanto explore`: bounded exhaustive exploration of the example models

    leanto explore <model> [--nodes N] [--proposers K] [--timeouts T]
                           [--depth D] [--max-states M] [--exact] [--json] <query>

    queries: explore | violates P | witness P | differ P Q | scenario EVENT...
             | list (models and properties)

The library is `Leanto.Explore` (Leanto/Explore/Core.lean), the models
`Examples.Explore.*`. The answer and trace go to stdout; the wall-clock time
and states/second go to stderr (so stdout can be snapshotted). -/

open Leanto.Explore Examples.Explore

def paxosConfig (opts : List (String × Nat)) : Paxos.Config :=
  let get k d := (opts.lookup k).getD d
  { nodes := get "nodes" 3, proposers := get "proposers" 2, timeouts := get "timeouts" 0 }

def raftConfig (opts : List (String × Nat)) : Raft.Config :=
  let get k d := (opts.lookup k).getD d
  { nodes := get "nodes" 3, timeouts := get "timeouts" 2, heartbeats := get "heartbeats" 0,
    requests := get "requests" 0, restarts := get "restarts" 0 }

def exploreModels (opts : List (String × Nat)) : List Packed :=
  let cfg := paxosConfig opts
  let rcfg := raftConfig opts
  [ .of (Paxos.model cfg) "single-decree Paxos (Examples.Paxos.step)" Paxos.properties,
    .of (Paxos.model cfg "paxos-own-value" PaxosMutant.stepOwnValue)
      "mutant: the proposer ignores values reported in promises" Paxos.properties,
    .of (Paxos.model cfg "paxos-ignore-promise" PaxosMutant.stepIgnorePromise)
      "mutant: acceptors accept ballots below their promise" Paxos.properties,
    .of (Raft.model rcfg) "Raft (Examples.Raft.step)" Raft.properties,
    .of (Raft.model rcfg "raft-forgetful-vote" Raft.stepForgetful)
      "mutant: a voter can vote twice in one term" Raft.properties ]

def modelName (p : Packed) : String := (p.name.splitOn " ").head!

def exploreUsage : String :=
  "usage: leanto explore <model> [bounds] [--depth D] [--max-states M] [--exact] [--json] <query>
  bounds: paxos*: --nodes N (3) --proposers K (2) --timeouts T (0)
          raft*:  --nodes N (3) --timeouts T (2) --heartbeats H (0) --requests C (0) --restarts R (0)
  queries: explore | violates P | witness P | differ P Q | scenario EVENT... | list"

/-- Split `--flag N` options (anywhere) and `--json` from the query words. -/
partial def parseOpts : List String → Except String (List (String × Nat) × Bool × List String)
  | [] => .ok ([], false, [])
  | "--json" :: rest => do let (o, _, q) ← parseOpts rest; return (o, true, q)
  | "--exact" :: rest => do let (o, j, q) ← parseOpts rest; return (("exact", 1) :: o, j, q)
  | flag :: rest =>
    if flag.startsWith "--" then
      match rest with
      | v :: rest' => match v.toNat? with
        | some n => do let (o, j, q) ← parseOpts rest'; return ((flag.drop 2 |>.toString, n) :: o, j, q)
        | none => .error s!"{flag} needs a number, got {v}"
      | [] => .error s!"{flag} needs a number"
    else do let (o, j, q) ← parseOpts rest; return (o, j, flag :: q)

def parseQuery : List String → Except String Query
  | ["explore"] => .ok .explore
  | ["violates", p] => .ok (.violates p)
  | ["witness", p] => .ok (.witness p)
  | ["differ", p, q] => .ok (.differ p q)
  | "scenario" :: evs => .ok (.scenario evs)
  | _ => .error exploreUsage

def explore (args : List String) : IO UInt32 := do
  match args with
  | [] | ["list"] | ["--help"] =>
    IO.println exploreUsage
    for p in exploreModels [] do
      IO.println s!"\n{modelName p}: {p.description}"
      for (n, d) in p.properties do IO.println s!"  {n}: {d}"
    return if args.isEmpty then 2 else 0
  | name :: rest =>
    match parseOpts rest with
    | .error e => IO.eprintln e; return 2
    | .ok (opts, json, qargs) =>
    let some m := (exploreModels opts).find? (modelName · == name)
      | IO.eprintln s!"unknown model {name}; known: {", ".intercalate ((exploreModels []).map modelName)}"; return 2
    match parseQuery qargs with
    | .error e => IO.eprintln e; return 2
    | .ok q =>
    let lim : Limits := { maxDepth := (opts.lookup "depth").getD 1000, maxStates := (opts.lookup "max-states").getD 5000000,
                          exact := opts.lookup "exact" == some 1 }
    match ← m.run lim q with
    | .error e => IO.eprintln e; return 2
    | .ok r =>
      if json then IO.println r.toJson.compress else IO.print r.render
      IO.eprintln (timeLine r.stats)
      return 0

/-! ## `leanto check` and `leanto summary`: Specs ↔ Proofs (Leanto/Specs.lean) -/

/-- `Specs` names the module `Specs.lean` if it exists, plus every module in
the directory `Specs/`. -/
partial def expandModule (root : System.FilePath) (arg : String) : IO (Array Name) := do
  let base : System.FilePath := root / (arg.replace "." "/")
  let pre := root.toString ++ "/"
  let mut mods := #[]
  if ← (base.addExtension "lean").pathExists then mods := mods.push arg.toName
  if ← base.isDir then
    let files ← base.walkDir
    for f in files.qsort (·.toString < ·.toString) do
      if f.extension == some "lean" then
        let rel := (f.withExtension "").toString
        let rel := if rel.startsWith pre then (rel.drop pre.length).toString else rel
        mods := mods.push (rel.replace "/" ".").toName
  if mods.isEmpty then throw <| IO.userError s!"no module or directory {arg} in {root}"
  return mods

def specReport (args : List String) : IO (Option (Environment × Leanto.Specs.Report)) := do
  if args.isEmpty then IO.eprintln usage; return none
  -- the same project setup as `gen` (`--root`, toolchain check, search path)
  let root? ← rootRef.get
  let mods ← args.toArray.flatMapM (expandModule (root?.getD "."))
  let (sysroot, sp) ← Leanto.Host.setup root?
  initSearchPath sysroot sp
  let env ← importModules (mods.map ({ module := · })) {} (trustLevel := 1024) (loadExts := true)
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

def run : List String → IO UInt32
  | ["list", mod] => do
    let env ← loadEnv mod.toName
    for n in Leanto.exportedDecls env do
      IO.println n
    return 0
  | "dump-lcnf" :: mod :: rest => dumpLcnf mod.toName rest
  | ["dump-ir", mod] => dumpIr mod.toName
  | ["gen", mod, "--to", lang, "--out", out] =>
    if ["ts", "rb", "py", "go", "java", "rs"].contains lang then gen mod.toName lang out
    else do IO.eprintln usage; return 2
  | ["gen", mod, "--to", "go", "--out", out, "--module", path] => gen mod.toName "go" out path
  | "gen" :: mod :: "--to" :: "ts" :: "--out" :: out :: opts => do
    let codecs := !opts.contains "--no-codecs"
    let style := match opts.filter (· != "--no-codecs") with
      | [] => some .ts
      | ["--ts-imports", s] => Leanto.Backend.TSImports.ImportStyle.ofString? s
      | _ => none
    match style with
    | some style => gen mod.toName "ts" out (tsImports := style) (tsCodecs := codecs)
    | none => do IO.eprintln usage; return 2
  | "explore" :: rest => explore rest
  | "check" :: rest => checkSpecs rest
  | "summary" :: rest => summary rest
  | _ => do
    IO.eprintln usage
    return 2

unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  match args with
  | ["--version"] =>
    IO.println s!"leanto {Leanto.Host.version} (Lean {Lean.versionString})"; return 0
  | "--root" :: dir :: rest => rootRef.set (some dir); run rest
  | _ => run args
