import Examples.PaxosTwoProposers
import Std.Data.HashSet

/-!
Lean's own answer for `tests/machine/paxos-two.sh`: `Machine.check` on the
two-proposer Paxos machine, printed raw. A compiled executable
(`paxos-two-answers`, dev/lakefile.toml): through the interpreter this
check takes minutes. The script compares the CLI's stdout with it.

`paxos-two-answers model` prints how many states the model itself
(`Examples.Model.Paxos`, its own `events`, `step` and `BEq`) reaches at the
same bounds: a search that shares nothing with `Leanto.Machine`'s.
-/

open Examples.Model.Paxos in
def modelStates (cfg : Config) : Nat := Id.run do
  let init := State.init cfg
  let mut seen : Std.HashSet State := {init}
  let mut todo := #[init]
  let mut i := 0
  while i < todo.size do
    let s := todo[i]!
    for e in events cfg s do
      let s' := step Examples.Paxos.step s e
      unless seen.contains s' do
        seen := seen.insert s'
        todo := todo.push s'
    i := i + 1
  return todo.size

def main : List String → IO Unit
  | ["model"] => IO.println (modelStates Examples.PaxosSymmetric.cfg22)
  | _ => IO.print ((Examples.PaxosTwoProposers.paxosTwoProposersAgreement.check
    "Examples.PaxosTwoProposers.paxosTwoProposersAgreement").text)
