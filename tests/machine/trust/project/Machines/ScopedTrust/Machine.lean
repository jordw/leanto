import Leanto
import Machines.ScopedTrust.Types

/-! A machine over a state type whose `BEq` calls every state equal, with
the instances `scoped` (`Types.lean`) and open only at this
declaration. The invariant fails at the fourth state, which the search
never sees. It must be refused (`tests/machine/trust/scoped.sh`). -/

namespace Machines.ScopedTrust.Machine

open Leanto

inductive Tick where
  | tick
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

open Machines.ScopedTrust.Types in
@[leanto_machine] def scopedLossyBeq : Machine V Tick where
  init := ⟨0⟩
  step s _ := if s.n < 3 then some ⟨s.n + 1⟩ else none
  inputs := [.tick]
  invariants := [⟨"small", fun s => s.n < 2⟩]

end Machines.ScopedTrust.Machine
