import Lean
import Leanto

open Lean

def usage : String :=
  "usage: leanto list <Module>                       list declarations tagged @[leanto]
       leanto dump-lcnf <Module> [--stage stored|fresh|early] [Decl...]
                                                  print LCNF of @[leanto] defs (and extra decls)
       leanto dump-ir <Module>                    print Core IR as JSON
       leanto gen <Module> --to ts|rb|py|java --out <dir>
                                                  generate TypeScript, Ruby, Python or Java into <dir>
       leanto gen <Module> --to go --out <dir> [--module <path>]
                                                  generate a Go module (default path leanto.gen)
       leanto gen <Module> --to rs --out <dir>    generate a Rust crate into <dir>"

/-- Import `mod` with environment extensions loaded: without `loadExts`, matcher
info, instances and other extension state are missing, and the LCNF passes
silently do less (e.g. `match_1` is not inlined into `cases`). -/
def loadEnv (mod : Name) : IO Environment := do
  initSearchPath (← findSysroot)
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

def gen (mod : Name) (lang : String) (out : System.FilePath) (goModule := "leanto.gen") : IO UInt32 := do
  let some mods ← lowerModule mod | return 1
  let files := match lang with
    | "rb" => Leanto.Backend.Ruby.generate mods
    | "rs" => Leanto.Backend.Rust.generate mod mods
    | "py" => Leanto.Backend.Python.generate mods
    | "go" => Leanto.Backend.Go.generate mods goModule
    | "java" => Leanto.Backend.Java.generate mods
    | _ => Leanto.Backend.TS.generate mods
  for (path, contents) in files do
    let file := out / path
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.FS.writeFile file contents
    IO.println s!"wrote {file}"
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
  | _ => do
    IO.eprintln usage
    return 2

unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  run args
