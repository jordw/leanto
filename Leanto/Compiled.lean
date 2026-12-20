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
links. If any step is not possible (no objects, no `leanc`), `prepare` says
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
  let mut key := ""
  let mut buildDir : FilePath := "."
  -- (object, source to compile it from if the object is missing)
  let mut parts : Array (FilePath × Option FilePath) := #[]
  for m in todo do
    let (o, c, b) ← objectOf m
    buildDir := b
    if ← o.pathExists then
      key := key ++ (← stamp o); parts := parts.push (o, none)
    else if ← c.pathExists then
      key := key ++ (← stamp c); parts := parts.push (o, some c)
    else return some s!"no compiled code for {m} ({o} or {c}; build the project with `lake build` first)"
  let cache := buildDir / "leanto-check"
  IO.FS.createDirAll cache
  let id := (hash key).toNat
  let so := cache / s!"machines-{id}.so"
  unless ← so.pathExists do
    -- compile the missing objects, in parallel
    let mut jobs : Array (FilePath × Task (Except IO.Error IO.Process.Output)) := #[]
    let mut objs : Array FilePath := #[]
    for (o, c?) in parts, i in 0...* do
      match c? with
      | none => objs := objs.push o
      | some c =>
        let out := cache / s!"machines-{id}-{i}.o"
        objs := objs.push out
        let t ← IO.asTask (prio := .dedicated) <| IO.Process.output
          { cmd := leanc.toString,
            args := #["-c", "-o", out.toString, c.toString, "-DLEAN_EXPORTING", "-DNDEBUG", "-O3", "-fPIC"] }
        jobs := jobs.push (c, t)
    for (c, t) in jobs do
      match t.get with
      | .error e => return some s!"compiling {c} failed: {e}"
      | .ok out => if out.exitCode != 0 then return some s!"compiling {c} failed: {out.stderr.trimAscii}"
    let tmp := cache / s!"machines-{id}.{← IO.monoNanosNow}.tmp.so"
    let out ← IO.Process.output { cmd := leanc.toString, args := #["-shared", "-o", tmp.toString] ++ objs.map (·.toString) }
    if out.exitCode != 0 then
      return some s!"linking the compiled modules failed: {out.stderr.trimAscii}"
    IO.FS.rename tmp so
    for o in objs do if o.parent == some cache then IO.FS.removeFile o
  loadDynlib so
  return none

/-- Prepare compiled steps for the machines among `mods` (before the import
that evaluates them). Prints a note on stderr when it cannot. -/
def prepare (sysroot : FilePath) (mods : Array Name) : IO Unit := do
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
