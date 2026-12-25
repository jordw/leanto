import Leanto
import Leanto.Cli.Main
import Leanto.Cli.Gen
import Leanto.Cli.ModelsCmd
import Leanto.Cli.MachinesCmd
/-! What the `leanto` command was built from: `Leanto.Host.sameBuild` compares it with the leanto that a project's modules were built with. -/
namespace Leanto.Build
open Lean Elab Term

/-- Each of leanto's modules, with the hashes of its source and of its `.olean`. -/
elab "built_from%" : term => do
  let mut all : Array (String × UInt64 × UInt64) := #[]
  for m in (← getEnv).header.moduleNames do
    if m.getRoot == `Leanto then
      if let some h ← Leanto.Host.hashes m then all := all.push (m.toString, h)
  return toExpr (all.toList.map fun (m, s, o) => (m, s.toNat, o.toNat))

def modules : List (String × Nat × Nat) := built_from%

end Leanto.Build
