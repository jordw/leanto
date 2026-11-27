import Lean
import Leanto

open Lean

def usage : String :=
  "usage: leanto list <Module>                       list declarations tagged @[leanto]
       leanto dump-lcnf <Module> [--stage stored|fresh|early] [Decl...]
                                                  print LCNF of @[leanto] defs (and extra decls)"

def loadEnv (mod : Name) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules #[{ module := mod }] {} (trustLevel := 1024)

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

def main : List String → IO UInt32
  | ["list", mod] => do
    let env ← loadEnv mod.toName
    for n in Leanto.exportedDecls env do
      IO.println n
    return 0
  | "dump-lcnf" :: mod :: rest => dumpLcnf mod.toName rest
  | _ => do
    IO.eprintln usage
    return 2
