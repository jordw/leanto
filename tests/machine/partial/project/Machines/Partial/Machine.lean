import Leanto
import Machines.Partial.Helper

namespace Machines.Partial
open Leanto

/-- Counts up by `delta` while below 3 (`delta` is in `Helper.lean`, inlined into the compiled step). -/
@[leanto_machine] def counter : Machine Nat Nat where
  init := 0
  step s _ := if s < 3 then some (s + delta) else none
  inputs := [0]
  invariants := [⟨"small", fun s => s < 5⟩]

end Machines.Partial
