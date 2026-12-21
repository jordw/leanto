import Examples.PaxosSymmetric

/-!
# Paxos with two proposers, checked

`Examples.PaxosSymmetric.paxosTwoProposers`, tagged so `leanto check` runs
it: 2 nodes, 2 proposers (both live), no timeouts, every invariant of
`PaxosMachine` (`agreement`, and the transition specs, among them), the
step of `Examples/Paxos.lean`. 49696 reachable states, about 20 seconds as
compiled code (`Leanto/Machine/Compiled.lean`; several minutes in the interpreter),
and it must pass: `Examples/PaxosSymmetric.lean`'s mutant of the same bounds
fails `agreement`, which is what makes this pass mean something. A bounded
model: only these inputs and these bounds.
-/

namespace Examples.PaxosTwoProposers
open Leanto Examples.PaxosMachine Examples.Explore.Paxos

/-- Agreement and the other invariants, 2 nodes and 2 proposers. -/
@[leanto_machine] def paxosTwoProposersAgreement : Machine St Ev :=
  Examples.PaxosSymmetric.paxosTwoProposers

end Examples.PaxosTwoProposers
