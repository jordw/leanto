import Lean
import Leanto

open Lean

def usage : String :=
  "usage: leanto list <Module>   list declarations tagged @[leanto]"

def loadEnv (mod : Name) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules #[{ module := mod }] {} (trustLevel := 1024)

def main : List String → IO UInt32
  | ["list", mod] => do
    let env ← loadEnv mod.toName
    for n in Leanto.exportedDecls env do
      IO.println n
    return 0
  | _ => do
    IO.eprintln usage
    return 2
