import Lean
import Leanto.Machine

/-!
# Compiled steps for `leanto check`

A machine's `step` is an ordinary Lean function. Run through Lean's
interpreter it costs tens of microseconds a call, and a search makes
millions. When the machine modules have been built by Lake, their compiled
code (`.lake/build/ir/<Module>.c.o.export`, Lake's own objects) is already on
disk: `prepare` links the objects of the modules the check needs (every
imported module whose code is not already in the `leanto` binary or the Lean
toolchain) into one shared library, loads it, and the import that follows
runs the modules' native initializers, so the interpreter finds native code
for every function it is asked to run (Lean's own `--load-dynlib` mechanism).
The library is cached under `<build>/leanto-check/`, keyed by the objects it
links, their modules' `.olean` hashes and the toolchain (`lean --version`
and the `leanc` path); a `.c` much older than its `.olean` is refused as
stale, and a `.c.o.export` older than its `.c` is rebuilt from the `.c`.
If any step is not possible (no objects, no `leanc`), `prepare` says
so on stderr and the check runs in the interpreter, with the same output.
`LEANTO_INTERPRET=1` forces the interpreter. Results never depend on which
runs: the same Lean code is evaluated either way.
-/

namespace Leanto.Compiled
open Lean System

/-- Lean's own probe (the one `importModules` uses): run the module's native
initializer if there is one; `false` if its code is not in this process. -/
@[extern "lean_run_mod_init_core"]
private unsafe opaque runModInitCore (sym : @& String) : IO Bool

/-- Whether `m`'s code is in this process already: the toolchain's shared
library, the `leanto` binary, or a library loaded earlier. -/
def isNative (sysroot : FilePath) (m : Name) (pkg? : Option String) : IO Bool := do
  if (← findOLean m).toString.startsWith sysroot.toString then return true
  unsafe runModInitCore (mkModuleInitializationFunctionName m pkg?)

/-- A module's data, whether it carries an `@[leanto_machine]` entry, and
its Lake package (what prefixes its native symbols). -/
def readMod (m : Name) : IO (ModuleData × Bool × Option String) := do
  let (data, _) ← readModuleData (← findOLean m)
  let has := data.entries.any fun (n, es) => n == machineAttr.ext.name && !es.isEmpty
  -- `Lean.modPkgExt`: one entry, the module's `Option PkgId`
  let pkg? : Option String := match data.entries.find? (·.1 == (Name.mkNum `_private.Lean.Compiler.ModPkgExt 0 ++ `Lean.modPkgExt)) with
    | some (_, es) =>
      if h : 0 < es.size then (unsafe unsafeCast es[0] : Option String) else none
    | none => none
  return (data, has, pkg?)

/-- The modules not yet native that `mods` need, imports first. -/
partial def needed (sysroot : FilePath) (mods : Array Name) : IO (Array Name) := do
  let rec go (m : Name) (seen : Std.HashSet Name) (out : Array Name) :
      IO (Std.HashSet Name × Array Name) := do
    if seen.contains m then return (seen, out)
    let seen := seen.insert m
    let (data, _, pkg?) ← readMod m
    if ← isNative sysroot m pkg? then return (seen, out)
    let mut st := (seen, out)
    for i in data.imports do
      st ← go i.module st.1 st.2
    return (st.1, st.2.push m)
  let mut st : Std.HashSet Name × Array Name := ({}, #[])
  for m in mods do st ← go m st.1 st.2
  return st.2

/-- Where module `A.B` (olean `<build>/lib/lean/A/B.olean`) keeps its
compiled code in its build directory: `(<build>/ir/A/B.c.o.export, the
`.c` Lake emitted beside it, <build>)`. -/
def objectOf (m : Name) : IO (FilePath × FilePath × FilePath) := do
  let olean ← findOLean m
  let rel := FilePath.mk (String.intercalate "/" (m.components.map toString))
  let mut dir := olean.parent.getD "."
  for _ in m.components.drop 1 do dir := dir.parent.getD "."
  -- dir = <build>/lib/lean
  let build := (dir.parent.getD ".").parent.getD "."
  return (build / "ir" / (rel.withExtension "c.o.export"), build / "ir" / (rel.withExtension "c"), build)

/-- `(size, mtime)` of a file, as a string, for a cache key. -/
def stamp (f : FilePath) : IO String := do
  let md ← f.metadata
  return s!"{f}:{md.byteSize}:{md.modified.sec}.{md.modified.nsec}\n"

/-- Whether `a`'s mtime is strictly older than `b`'s. -/
def olderThan (a b : FilePath) : IO Bool := do
  let ma ← a.metadata
  let mb ← b.metadata
  return ma.modified.sec < mb.modified.sec ||
    (ma.modified.sec == mb.modified.sec && ma.modified.nsec < mb.modified.nsec)

/-- Whether `a` is older than `b` by more than `graceSec` seconds.
Lake writes a module's `.olean` and `.c` in one `lean` invocation,
milliseconds apart; a `.c` older than its `.olean` by more than this
grace was not written by that invocation (a stale leftover of another
build), while a smaller gap is the same invocation's writing order. -/
def muchOlderThan (graceSec : Int) (a b : FilePath) : IO Bool := do
  let ma ← a.metadata
  let mb ← b.metadata
  return ma.modified.sec + graceSec < mb.modified.sec

/-- The cache-key fragment for `m`'s `.olean`: the contents of the
`<olean>.hash` file Lake writes beside it (it changes exactly when the
`.olean` does), or the `.olean`'s `(size, mtime)` stamp when Lake wrote
no hash file (built by plain `lean`). Keying on the `.olean` as well as
the compiled object means a rebuilt module never reuses a `.so` linked
from objects of its previous build. -/
def oleanKey (m : Name) : IO String := do
  let olean ← findOLean m
  let hashFile : FilePath := ⟨olean.toString ++ ".hash"⟩
  if ← hashFile.pathExists then
    try
      let h ← IO.FS.readFile hashFile
      let h := (h.splitOn "\n").headD "" |>.trimAscii.toString
      unless h.isEmpty do return s!"{m}:olean-hash:{h}\n"
    catch _ => pure ()
  stamp olean

/-- The toolchain fragment of a cache key: the `leanc` path and
`lean --version`'s output, so a `.so` linked with one toolchain is never
reused by another. `lean` sits beside `leanc` in the sysroot; a failed
version probe contributes the path alone. -/
def toolchainKey (sysroot : FilePath) (leanc : FilePath) : IO String := do
  let lean := sysroot / "bin" / "lean"
  let out? ← try
    pure (some (← IO.Process.output { cmd := lean.toString, args := #["--version"] }))
  catch _ => pure none
  let version := (out?.map (·.stdout.trimAscii.toString)).getD ""
  return s!"leanc:{leanc} lean:{lean} {version}\n"

/-- Link and load the compiled code of the modules `mods` need. `none`: done
(or nothing to do); `some why`: not possible, run in the interpreter.
A module's object is the one Lake built with its library
(`.c.o.export`), or else compiled here from the `.c` Lake emitted (as
Lake would, `-DLEAN_EXPORTING`), in parallel, and cached. -/
def link (sysroot : FilePath) (mods : Array Name) : IO (Option String) := do
  let todo ← needed sysroot mods
  if todo.isEmpty then return none
  -- `Leanto.Machine` is in the `leanto` binary: if it is not recognised as
  -- native, this binary's symbols are not what this probe expects, and
  -- loading objects would run its initializers twice
  if todo.contains `Leanto.Machine then
    return some "this leanto binary's own modules were not recognised"
  -- `LEANTO_COMPILED_LEANC` names another linker driver (the tests point it nowhere)
  let leanc := match ← IO.getEnv "LEANTO_COMPILED_LEANC" with
    | some p => FilePath.mk p
    | none => sysroot / "bin" / "leanc"
  unless ← leanc.pathExists do return some s!"no leanc in the toolchain ({leanc})"
  -- Stale-object guard. The `.c` is the input every compiled object is
  -- built from, and Lake writes it in the same `lean` invocation as the
  -- `.olean`: a `.c` much older than its `.olean` (beyond that
  -- invocation's writing skew) is a stale leftover of another build,
  -- and compiling or linking anything from it could run different code
  -- than the source being checked, so fall back to the interpreter.
  -- A `.c.o.export` older than its `.c` is not trusted either (Lake
  -- leaves it in place when the `.c` is rewritten with unchanged
  -- content, freshness by mtime alone is not Lake's invariant): the
  -- current `.c` is recompiled here instead. With no `.c`, a
  -- `.c.o.export` much older than its `.olean` is likewise refused.
  let mut key := ← toolchainKey sysroot leanc
  let mut buildDir : FilePath := "."
  -- (object, source to compile it from if the object is missing)
  let mut parts : Array (FilePath × Option FilePath) := #[]
  for m in todo do
    let (o, c, b) ← objectOf m
    let olean ← findOLean m
    buildDir := b
    key := key ++ (← oleanKey m)
    let cEx ← c.pathExists
    let oEx ← o.pathExists
    if cEx && (← muchOlderThan 10 c olean) then
      return some s!"compiled object {c} for {m} is older than its .olean {olean} (a stale object from another build? rebuild with `lake build`)"
    -- the `.c.o.export` is used only when it is not older than its `.c`
    -- (never stat a missing object: `&&` with a `←` operand hoists it)
    let mut useObj := false
    if oEx then
      if cEx then useObj := !(← olderThan o c)
      else useObj := true
    if useObj then
      if !cEx && (← muchOlderThan 10 o olean) then
        return some s!"compiled object {o} for {m} is older than its .olean {olean} (a stale object from another build? rebuild with `lake build`)"
      key := key ++ (← stamp o); parts := parts.push (o, none)
    else if cEx then
      key := key ++ (← stamp c); parts := parts.push (o, some c)
    else return some s!"no compiled code for {m} ({o} or {c}; build the project with `lake build` first)"
  let cache := buildDir / "leanto-check"
  IO.FS.createDirAll cache
  let id := (hash key).toNat
  let so := cache / s!"machines-{id}.so"
  unless ← so.pathExists do
    -- compile the missing objects, in parallel. Each intermediate object
    -- is named for this run (pid and a monotonic timestamp), never the
    -- bare `machines-{id}-{i}`: two concurrent runs with the same key
    -- must not write each other's outputs.
    let runTag := s!"{← IO.Process.getPID}-{← IO.monoNanosNow}"
    let cleanup (objs : Array FilePath) : IO Unit := do
      for o in objs do
        if o.parent == some cache then try IO.FS.removeFile o catch _ => pure ()
    let mut jobs : Array (FilePath × Task (Except IO.Error IO.Process.Output)) := #[]
    let mut objs : Array FilePath := #[]
    for (o, c?) in parts, i in 0...* do
      match c? with
      | none => objs := objs.push o
      | some c =>
        let out := cache / s!"machines-{id}-{runTag}-{i}.o"
        objs := objs.push out
        let t ← IO.asTask (prio := .dedicated) <| IO.Process.output
          { cmd := leanc.toString,
            args := #["-c", "-o", out.toString, c.toString, "-DLEAN_EXPORTING", "-DNDEBUG", "-O3", "-fPIC"] }
        jobs := jobs.push (c, t)
    for (c, t) in jobs do
      match t.get with
      | .error e => cleanup objs; return some s!"compiling {c} failed: {e}"
      | .ok out =>
        if out.exitCode != 0 then
          cleanup objs; return some s!"compiling {c} failed: {out.stderr.trimAscii}"
    let tmp := cache / s!"machines-{id}.{runTag}.tmp.so"
    let out ← IO.Process.output { cmd := leanc.toString, args := #["-shared", "-o", tmp.toString] ++ objs.map (·.toString) }
    if out.exitCode != 0 then
      try IO.FS.removeFile tmp catch _ => pure ()
      cleanup objs
      return some s!"linking the compiled modules failed: {out.stderr.trimAscii}"
    IO.FS.rename tmp so
    cleanup objs
  loadDynlib so
  return none

/-- Modules, among the closure of `mods`'s imports outside the toolchain, whose
`.olean` is older than an import's: `(module, import)`. Lake builds a module
after its imports, so such an `.olean` was built against an older import: a
partial rebuild (only the helper module was rebuilt) leaves it, and its
compiled code, stale, and both the interpreter and the compiled steps run
the old definitions while the source says otherwise. The same holds for the
`.olean` an `lake build`-less edit leaves behind. -/
partial def staleImports (sysroot : FilePath) (mods : Array Name) : IO (Array (Name × Name)) := do
  let mtime (m : Name) : IO (Option (FilePath × IO.FS.SystemTime)) := do
    -- the project's own modules only: leanto's and the toolchain's are built by
    -- Lake in their own packages, where an import's `.olean` can be rewritten
    -- with the same content without rebuilding what imports it
    if [`Init, `Std, `Lean, `Leanto, `Lake].contains m.getRoot then return none
    let f ← findOLean m
    if f.toString.startsWith sysroot.toString then return none
    return some (f, (← f.metadata).modified)
  let rec go (m : Name) (seen : Std.HashSet Name) (out : Array (Name × Name)) :
      IO (Std.HashSet Name × Array (Name × Name)) := do
    if seen.contains m then return (seen, out)
    let seen := seen.insert m
    let some (_, t) ← mtime m | return (seen, out)
    let (data, _) ← readModuleData (← findOLean m)
    let mut st := (seen, out)
    for i in data.imports do
      if let some (_, ti) ← mtime i.module then
        if t.sec < ti.sec || (t.sec == ti.sec && t.nsec < ti.nsec) then
          st := (st.1, st.2.push (m, i.module))
      st ← go i.module st.1 st.2
    return st
  let mut st : Std.HashSet Name × Array (Name × Name) := ({}, #[])
  for m in mods do st ← go m st.1 st.2
  return st.2

/-- Prepare compiled steps for the machines among `mods` (before the import
that evaluates them). Prints a note on stderr when it cannot. -/
def prepare (sysroot : FilePath) (mods : Array Name) : IO Unit := do
  try
    let stale ← staleImports sysroot mods
    unless stale.isEmpty do
      let (m, i) := stale[0]!
      IO.eprintln s!"leanto check: warning: the build may be stale: {m}'s .olean is older than its import {i}'s ({stale.size} such module(s)); if {i} changed since, the machines are checked as last built, not as the source reads: run `lake build`"
  catch _ => pure ()
  if (← IO.getEnv "LEANTO_INTERPRET") == some "1" then return
  try
    let mut machineMods := #[]
    for m in mods do
      let (_, has, _) ← readMod m
      if has then machineMods := machineMods.push m
    if machineMods.isEmpty then return
    if let some why ← link sysroot machineMods then
      IO.eprintln s!"leanto check: note: the machines' steps run in the interpreter, which is slower ({why})"
  catch e =>
    IO.eprintln s!"leanto check: note: the machines' steps run in the interpreter, which is slower ({e})"

end Leanto.Compiled
