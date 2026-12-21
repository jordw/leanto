import Lean
import Leanto.Host
import Leanto.Explore
import Leanto.Contract
import Leanto.ContractData

/-!
# Explored models in the contract

`leanto explore <Module> <model> [bounds] --record <file>` runs every
property of a model and writes what it found: the model, its bounds, each
property's verdict with the states visited and whether the search was
complete, leanto's version, and the hash of the source files the model was
built from. `leanto contract --records <file|dir>...` and
`gen --proofs ... --records ...` read such files.

## When a record is used

A record counts for a function only if **all** of these hold, else it is
reported (`stale: ...`) and ignored, never printed as explored:

* its `leanto` version is the running one;
* every source file it names (the model's module and the project modules it
  imports, transitively: files under the project root, never `Lean`, `Std`,
  `Init`, `Lake` or `Leanto` themselves) exists and has the recorded hash;
* the model's declaration is in the module it names, and that module is built.

The model's existence is never enough: a model with no record, or a stale one,
adds nothing to a contract. Only a property that **held** (an invariant or a
transition property with no violation found) is listed; a property that was
violated, and a reachable property (a sanity witness, not a guarantee), never
make a function "explored within bounds".

## Which functions a model is attached to (the reach)

The same rules as the specs' (Leanto/Contract.lean): the model's declaration
is scanned for the public functions, through every definition of **the model's
own module** that it reaches, transitively; the scan never unfolds a
`@[leanto]` function's body (a model of `step` is not attached to the `apply`
that `step` calls) and never leaves the model's module. So a model is attached
to `f` when its definition, with the helpers in its module (the step function
as `step := f`, a helper `spec stepFn`, a property predicate), mentions `f`.
That is every mention, not only the step field: a property that calls `f` also
attaches the model to `f`. A function reached only through a `partial` helper
(an opaque constant, its body is not in the environment) is not seen.
-/

namespace Leanto.ExploreRecord

open Lean Leanto.Contract

/-- FNV-1a, 64 bits: no hashing library, no version drift. Not a security
hash: it tells a changed source from an unchanged one. -/
def fnv1a (bs : ByteArray) (seed : UInt64 := 0xCBF29CE484222325) : UInt64 :=
  bs.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001B3) seed

def hex16 (n : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 n.toNat)
  "".pushn '0' (16 - s.length) ++ s

/-- What a file hashes to: its size and the FNV-1a of its bytes. -/
def fileHash (p : System.FilePath) : IO String := do
  let bs ← IO.FS.readBinFile p
  return s!"fnv1a64:{hex16 (fnv1a bs)}:{bs.size}"

structure Named where
  name : String
  value : Nat
  deriving Inhabited, BEq, ToJson, FromJson

structure Source where
  file : String
  hash : String
  deriving Inhabited, BEq, ToJson, FromJson

/-- One property's result (`Leanto.Explore.Query`: `violates` for an invariant
or a transition property, `witness` for a reachable one). -/
structure PropResult where
  name : String
  /-- `invariant`, `transition` or `reachable` -/
  kind : String
  /-- `holds` (no violation found), `violated`, `reached`, `not reached` -/
  verdict : String
  /-- Every reachable state within the bounds was visited (no depth or state limit cut the search). -/
  complete : Bool
  truncated : Bool
  timedOut : Bool
  states : Nat
  transitions : Nat
  /-- The longest run explored. -/
  depth : Nat
  deriving Inhabited, BEq, ToJson, FromJson

structure Record where
  kind : String := "leanto-explore-record"
  format : Nat := 1
  leanto : String
  /-- The model's name (`paxos`) and its declaration. -/
  model : String
  decl : String
  /-- The module of `decl`: the model's reach never leaves it. -/
  module : String
  /-- The model's bounds (defaults applied) and the limits the run used that
  are not the explorer's defaults (`depth`, `max-states`, `timeout`). -/
  bounds : Array Named := #[]
  limits : Array Named := #[]
  exact : Bool := false
  noSymmetry : Bool := false
  sources : Array Source := #[]
  /-- The hash of `sources`, for a reader that wants one value. -/
  sourceHash : String
  properties : Array PropResult := #[]
  deriving Inhabited, BEq, ToJson, FromJson

def recordKind : String := "leanto-explore-record"

def combine (ss : Array Source) : String :=
  hex16 (fnv1a (String.toUTF8 (String.join (ss.toList.map fun s => s!"{s.file}\n{s.hash}\n"))))

/-- The project's own modules the model's module imports, itself first: those
with a source file under `root` (not `Lean`, `Std`, `Init`, `Lake`, `Leanto`). -/
def sourceModules (env : Environment) (root : System.FilePath) (start : Name) : IO (Array Name) := do
  let names := env.header.moduleNames
  let idx : Std.HashMap Name Nat := names.foldl (init := ({} : Std.HashMap Name Nat))
    (fun m n => m.insert n m.size)
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[start]
  let mut out := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some i := idx[n]? | continue
    if let some c := n.components.head? then
      if ["Lean", "Std", "Init", "Lake", "Leanto"].contains c.toString then continue
    unless ← (root / moduleFile n).pathExists do continue
    out := out.push n
    for imp in env.header.moduleData[i]!.imports do todo := todo.push imp.module
  return out.qsort Name.lt

/-- Lake's hash of a text file's contents, as its `.trace` files write it
(`Lake.computeTextFileHash`: `Hash.ofText`, the `Hashable` hash of the
`\r\n`-normalized text mixed into `Hash.nil`, 1723; 16 lowercase hex digits). -/
def lakeTextHash (s : String) : String := hex16 (mixHash 1723 (hash s.crlfToLf))

/-- The hashes a Lake trace records for a source file whose path ends in
`file` (Lake writes it as `[path, hash]`, the path as Lake saw it). -/
partial def traceSourceHashes (j : Json) (file : String) : Array String :=
  match j with
  | .arr #[.str k, .str h] =>
    if k == file || k.endsWith ("/" ++ file) then #[h] else #[]
  | .arr a => a.foldl (fun acc x => acc ++ traceSourceHashes x file) #[]
  | .obj kvs => kvs.foldl (fun acc _ v => acc ++ traceSourceHashes v file) #[]
  | _ => #[]

/-- Why the built `module` (the `.olean` this process imported) may not be
what its source `src` compiles to now, or `none` when the Lake trace of that
build names `src`'s current contents. A record hashes the sources on disk but
the explorer runs the build, so the two must be the same text: an edit without
`lake build` would otherwise give a record of the old model that reads as
current for the new source. -/
def builtMismatch? (module : Name) (src : System.FilePath) : IO (Option String) := do
  let olean ← try findOLean module catch _ => return some s!"{module} is not built"
  let trace := olean.withExtension "trace"
  let text ← try IO.FS.readFile trace catch _ =>
    return some s!"{module}: no Lake trace ({trace}), so its build cannot be matched to {src}"
  let some j := (Json.parse text).toOption
    | return some s!"{module}: its Lake trace ({trace}) is not JSON, so its build cannot be matched to {src}"
  let built := traceSourceHashes j (moduleFile module)
  if built.isEmpty then
    return some s!"{module}: its Lake trace ({trace}) names no source {moduleFile module}, so its build cannot be matched to {src}"
  if built.contains (lakeTextHash (← IO.FS.readFile src)) then return none
  return some s!"{module} was built from another version of {src}: run `lake build` before `leanto explore --record`"

/-- `tests/fixtures/machine/ExploreFingerprint.lean` → `tests.fixtures.machine.ExploreFingerprint`. -/
def moduleOfFile (file : String) : Name :=
  ((file.dropSuffix ".lean").toString.splitOn "/").foldl (fun n c => Name.str n c) .anonymous

/-- Why Lake would rebuild one of `mods` (or one of their imports) before using
it, or `none` when they are up to date. `builtMismatch?` matches each module's
build to its own source only: a module built against an older version of a
module it imports passes it. This asks Lake itself (`lake build --no-build`,
which exits 3 when a target is out of date), through the `lake` that runs
this process (`LAKE`, set by `lake exe` and `lake env`). `none` also when Lake
cannot answer (no `lake`, no workspace here): then the per-file check is all
there is. -/
def lakeOutOfDate? (mods : Array Name) : IO (Option String) := do
  if mods.isEmpty then return none
  let lake := (← IO.getEnv "LAKE").getD "lake"
  let out ← try IO.Process.output { cmd := lake, args := #["build", "--no-build"] ++ mods.map toString }
    catch _ => return none
  if out.exitCode == 3 then
    return some s!"Lake would rebuild {", ".intercalate (mods.toList.map toString)} or a module it imports: run `lake build`"
  return none

/-- The hashed sources of a model's module, files relative to `root`. `none`
when the module's own file is not under `root`. -/
def sourcesOf (env : Environment) (root : System.FilePath) (module : Name) : IO (Option (Array Source)) := do
  let ms ← sourceModules env root module
  unless ms.contains module do return none
  let mut out := #[]
  for m in ms do
    out := out.push { file := moduleFile m, hash := ← fileHash (root / moduleFile m) }
  return some (out.qsort (·.file < ·.file))

/-- Why a record may not be used now, or `none` when it may. -/
def staleReason (root : System.FilePath) (r : Record) : IO (Option String) := do
  if r.kind != recordKind || r.format != 1 then
    return some s!"not a format 1 leanto explore record ({r.kind} {r.format})"
  if r.leanto != Leanto.Host.version then
    return some s!"recorded with leanto {r.leanto}, this is leanto {Leanto.Host.version}"
  if r.sources.isEmpty then return some "it names no source file"
  if combine r.sources != r.sourceHash then return some "its sourceHash does not match its sources (edited by hand?)"
  unless r.exact do
    return some "a fingerprinted run (one before --record explored exact state sets) may have merged distinct states"
  if let some p := r.properties.find? (fun p => p.kind == "reachable" && p.verdict != "reached") then
    return some s!"its reachable property {p.name} was {p.verdict}, so its invariants may hold vacuously"
  for s in r.sources do
    let p := root / s.file
    unless ← p.pathExists do return some s!"{s.file} no longer exists"
    unless (← fileHash p) == s.hash do return some s!"{s.file} changed since the run"
  -- the code and reach `contract` reads come from the build, not the sources:
  -- the build must be of these sources, imports included
  for s in r.sources do
    if let some why ← builtMismatch? (moduleOfFile s.file) (root / s.file) then return some why
  if let some why ← lakeOutOfDate? (r.sources.map (moduleOfFile ·.file)) then return some why
  return none

/-! ## `leanto explore ... --record <file>` -/

open Leanto.Explore in
/-- Run every property of the model `args` names (`<model> [--bound N]...
[--depth D] [--max-states M] [--timeout S] [--exact] [--no-symmetry]`) and
write the record to `file`. Exit code: 1 if an invariant or transition
property is violated or a reachable one is not reached (as `check`), 2 on a
usage error, else 0. -/
def run (prog : String) (env : Environment) (root : System.FilePath) (entries : List ModelEntry)
    (args : List String) (file : String) : IO UInt32 := do
  match args with
  | [] => IO.eprintln s!"usage: {prog} <model> [--<bound> N]... --record <file>"; return 2
  | name :: rest =>
    let some e := entries.find? (Cli.ModelEntry.answers · name)
      | IO.eprintln s!"unknown model {name}; known: {", ".intercalate (entries.map (·.name))}"; return 2
    match Cli.parseOpts rest with
    | .error err => IO.eprintln err; return 2
    | .ok (opts, json, qargs) =>
    if json || !(qargs == [] || qargs == ["check"]) then
      IO.eprintln s!"{prog}: --record runs `check` (every property); it takes no query and no --json"; return 2
    let boundNames := e.params.map (·.name)
    if let some (f, _) := opts.find? fun (f, _) => !boundNames.contains f && !Cli.limitFlags.contains f then
      IO.eprintln s!"unknown option --{f} for {name}; its bounds: {if boundNames.isEmpty then "none" else
        ", ".intercalate (boundNames.map ("--" ++ ·))}; limits: --depth, --max-states, --timeout, --exact, --no-symmetry"
      return 2
    let some modIdx := env.getModuleIdxFor? e.decl.toName
      | IO.eprintln s!"{prog}: {e.decl} is not in an imported module"; return 2
    let module := env.header.moduleNames[modIdx.toNat]!
    let some sources ← sourcesOf env root module
      | IO.eprintln s!"{prog}: the source of module {module} is not under the project root {root} (--root), so a record could not name it"
        return 2
    -- the run explores the build; the record names the sources: refuse unless they agree
    let mods ← sourceModules env root module
    for m in mods do
      if let some why ← builtMismatch? m (root / moduleFile m) then
        IO.eprintln s!"{prog}: no record written: {why}"; return 2
    if let some why ← lakeOutOfDate? mods then
      IO.eprintln s!"{prog}: no record written: {why}"; return 2
    let p := e.build (opts.lookup ·)
    -- a record always stores exact states: a fingerprint is the model's own
    -- `Hashable`, which may merge distinct states, and a record's "every
    -- reachable state" must not rest on it (--exact is accepted and implied)
    let lim : Limits := { maxDepth := (opts.lookup "depth").getD 1000, maxStates := (opts.lookup "max-states").getD 5000000,
                          exact := true, noSymmetry := opts.lookup "no-symmetry" == some 1,
                          timeoutMs := 1000 * (opts.lookup "timeout").getD 0 }
    let mut props : Array PropResult := #[]
    let mut failed := 0
    IO.println s!"{p.name}: {p.properties.length} properties"
    for (n, k, _) in p.properties do
      let q := if k == .reachable then Query.witness n else Query.violates n
      match ← p.run lim q with
      | .error err => IO.eprintln err; return 2
      | .ok r =>
        let st := r.stats
        let verdict := match k, r.found with
          | .reachable, true => "reached"
          | .reachable, false => "not reached"
          | _, true => "violated"
          | _, false => "holds"
        let bad := verdict == "violated" || verdict == "not reached"
        if bad then failed := failed + 1
        let scope := if st.complete then "every reachable state" else "search cut short"
        IO.println s!"  {if bad then "FAIL" else "ok  "} {k.name} {n}: {verdict} ({st.states} states, {scope})"
        let pr : PropResult := {
          name := n, kind := k.name, verdict := verdict, complete := st.complete,
          truncated := st.truncated, timedOut := st.timedOut, states := st.states,
          transitions := st.transitions, depth := st.depth }
        props := props.push pr
    let dflt : Limits := {}
    let limits := #[("depth", lim.maxDepth, dflt.maxDepth), ("max-states", lim.maxStates, dflt.maxStates),
        ("timeout", (opts.lookup "timeout").getD 0, 0)].filterMap fun (k, v, d) =>
      if v == d then none else some ({ name := k, value := v } : Named)
    let record : Record := {
      leanto := Leanto.Host.version, model := p.name, decl := e.decl, module := module.toString
      bounds := e.params.toArray.map fun b => { name := b.name, value := (opts.lookup b.name).getD b.default }
      limits, exact := lim.exact, noSymmetry := lim.noSymmetry
      sources, sourceHash := combine sources, properties := props }
    let path : System.FilePath := file
    if let some d := path.parent then IO.FS.createDirAll d
    -- written beside it, then renamed over it: an interrupted run leaves the
    -- old record (or none), never half of one
    let tmp : System.FilePath := path.toString ++ s!".tmp-{← IO.Process.getPID}"
    IO.FS.writeFile tmp ((toJson record).pretty ++ "\n")
    IO.FS.rename tmp path
    IO.println s!"record: {file} ({sources.size} source file(s), hash {record.sourceHash})"
    return if failed == 0 then 0 else 1

/-! ## Reading records -/

/-- The records under `paths` (a file, or a directory searched for `*.json`),
split into the current ones and the problems. -/
structure Loaded where
  fresh : Array (String × Record) := #[]
  /-- `path: stale: why` or `path: why`, for each record that is not used. -/
  stale : Array String := #[]

/-- The `.json` files under a directory, sorted. -/
def jsonFiles (p : System.FilePath) : IO (Array System.FilePath) := do
  if ← p.isDir then
    let fs ← (← p.walkDir).filterM fun f => return f.extension == some "json" && !(← f.isDir)
    return fs.qsort (·.toString < ·.toString)
  else return #[p]

def load (root : System.FilePath) (paths : List String) : IO Loaded := do
  let mut out : Loaded := {}
  let mut seen : Std.HashSet String := {}
  for p in paths do
    unless ← (System.FilePath.mk p).pathExists do
      out := { out with stale := out.stale.push s!"{p}: no such file or directory" }
      continue
    let direct := !(← (System.FilePath.mk p).isDir)
    for f in ← jsonFiles p do
      let fs := f.toString
      if seen.contains fs then continue
      seen := seen.insert fs
      let text ← match ← (IO.FS.readFile f).toBaseIO with
        | .ok t => pure t
        | .error e => out := { out with stale := out.stale.push s!"{fs}: cannot be read: {e}" }; continue
      -- a directory may hold other JSON, which is skipped; a file that is not JSON
      -- at all (a record cut short), one that says it is a record and does not
      -- decode, and any file named on the command line that is not a record, are
      -- reported: none is ever silently passed over
      let parsed : Except String Record := do
        let j ← Json.parse text |>.mapError (s!"not JSON: {·}")
        let kind := (j.getObjValAs? String "kind").toOption
        unless kind == some recordKind do
          throw s!"not a leanto explore record (no \"kind\": \"{recordKind}\")"
        fromJson? j |>.mapError (s!"a leanto explore record that does not decode: {·}")
      match parsed with
      | .error err =>
        if direct || !err.startsWith "not a leanto explore record" then
          out := { out with stale := out.stale.push s!"{fs}: {err}" }
      | .ok r =>
        match ← staleReason root r with
        | some why => out := { out with stale := out.stale.push s!"{fs}: stale: {why} (record {r.model}; rerun `leanto explore ... --record`)" }
        | none => out := { out with fresh := out.fresh.push (fs, r) }
  return out

/-- Print what `load` would not use. -/
def report (l : Loaded) : IO Unit := do
  for s in l.stale do IO.eprintln s

/-! ## Attaching records to functions -/

/-- For each public function `fns` a fresh record's model reaches, the
properties that held, as the contract lists them. `env` must contain the
records' modules (`modules`). -/
def explored (env : Environment) (fns : Std.HashSet Name) (recs : Array (String × Record)) :
    Array (String × Array (Name × ExploredRef)) × Array String := Id.run do
  let mut out := #[]
  let mut notes := #[]
  for (path, r) in recs do
    let decl := r.decl.toName
    let some (.defnInfo d) := env.find? decl
      | notes := notes.push s!"{path}: stale: {r.decl} is no longer a definition; ignored"; continue
    if (Leanto.Specs.moduleOf env decl).toString != r.module then
      notes := notes.push s!"{path}: stale: {r.decl} is no longer in {r.module}; ignored"; continue
    let modName := r.module.toName
    let m := (scan env fns.contains (fun c => !fns.contains c && Leanto.Specs.moduleOf env c == modName)
      d.value false none).run {} |>.2
    -- a function the model only assumes (a guard's condition, a hypothesis)
    -- is not one it explores, as a spec that only assumes it does not count
    let reached := m.result.toList.map (·.1)
    let bounds := (r.bounds ++ r.limits).map fun b => (b.name, b.value)
    let refs := r.properties.filterMap fun p =>
      if p.kind != "reachable" && p.verdict == "holds" then
        some ({ model := r.model, property := p.name, bounds, states := p.states, complete := p.complete } : ExploredRef)
      else none
    out := out.push (path, (reached.eraseDups.toArray.qsort Name.lt).flatMap fun f => refs.map (f, ·))
  return (out, notes)

def boundsKey (e : ExploredRef) : String := ",".intercalate (e.bounds.toList.map fun (k, v) => s!"{k}={v}")

/-- The exploration references by function name, sorted and without duplicates. -/
def byFunction (xs : Array (String × Array (Name × ExploredRef))) : Name → Array ExploredRef :=
  let all := xs.flatMap (·.2)
  fun f =>
    let mine := (all.filter (·.1 == f)).map (·.2)
    (mine.foldl (fun (acc : Array ExploredRef) e => if acc.contains e then acc else acc.push e) #[]).qsort
      fun a b => a.model < b.model || (a.model == b.model && a.property < b.property)
        || (a.model == b.model && a.property == b.property && boundsKey a < boundsKey b)

/-- The modules of fresh records, to import beside the contract's. -/
def modules (recs : Array (String × Record)) : Array Name :=
  (recs.map fun (_, r) => r.module.toName).foldl (fun acc m => if acc.contains m then acc else acc.push m) #[]

end Leanto.ExploreRecord
