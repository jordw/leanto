import Examples.Explore.Paxos

/-!
# Paxos mutants

Copies of `Examples.Paxos.step`, each with one classic bug, explored with the
same model and properties as the real protocol (`Examples.Explore.Paxos`). The
explorer must find an agreement violation in each: that is the evidence that
"no violation within the bound" for the real `step` means something.

- `stepOwnValue`: after a quorum of promises the proposer proposes its own
  value instead of adopting the highest-ballot value already accepted
  (`pickValue` ignored).
- `stepIgnorePromise`: an acceptor accepts any ballot, even one below the
  ballot it promised not to go under.
-/

namespace Examples.Explore.PaxosMutant
open Leanto.Explore
open Examples.Paxos

/-- `onPromise` with the bug: proposes `n.proposal`, ignoring the values
reported in the promises. -/
def onPromiseOwn (n : Node) (src : NodeId) (b : Ballot) (_acc : Option (Ballot × Value)) :
    Node × List Packet :=
  if n.phase != .preparing || !(b == n.ballot) || n.promises.any (·.1 == src) then (n, [])
  else
    let promises := (src, _acc) :: n.promises
    if promises.length < quorum n then ({ n with promises }, [])
    else
      let v := n.proposal.getD ""   -- BUG: should be `pickValue (n.proposal.getD "") promises`
      ({ n with promises, phase := .accepting v }, broadcast n (.accept b v))

/-- `onAccept` with the bug: no check against the promise. -/
def onAcceptAny (n : Node) (src : NodeId) (b : Ballot) (v : Value) : Node × List Packet :=
  -- BUG: should only accept if `n.promised ≤ b`
  ({ n with promised := some b, accepted := some (b, v) }, reply n src (.accepted b))

/-- `Examples.Paxos.step`, with the promise and accept handlers as parameters. -/
def stepWith (onPromise' : Node → NodeId → Ballot → Option (Ballot × Value) → Node × List Packet)
    (onAccept' : Node → NodeId → Ballot → Value → Node × List Packet) (n : Node) : Event → Node × List Packet
  | .propose v =>
    if n.chosen.isSome then (n, []) else startRound { n with proposal := some v }
  | .timeout =>
    match n.phase with
    | .preparing | .accepting _ => startRound n
    | _ => (n, [])
  | .recv { src, msg, .. } =>
    match msg with
    | .prepare b => onPrepare n src b
    | .promise b acc => onPromise' n src b acc
    | .nack b p => (onNack n b p, [])
    | .accept b v => onAccept' n src b v
    | .accepted b => onAccepted n src b
    | .decided v => ({ n with chosen := some v, phase := .done }, [])

def stepOwnValue := stepWith onPromiseOwn onAccept
def stepIgnorePromise := stepWith onPromise onAcceptAny

/-- mutant: the proposer ignores values reported in promises -/
@[leanto_explore] def paxosOwnValue (cfg : Paxos.Config) : Spec Paxos.State Paxos.Ev :=
  Paxos.spec cfg "paxos-own-value" stepOwnValue

/-- mutant: acceptors accept ballots below their promise -/
@[leanto_explore] def paxosIgnorePromise (cfg : Paxos.Config) : Spec Paxos.State Paxos.Ev :=
  Paxos.spec cfg "paxos-ignore-promise" stepIgnorePromise

/-- `stepWith` with the real handlers is the real `step`: the mutants differ
from it only in the handler they replace. -/
theorem stepWith_real : stepWith onPromise onAccept = step := by
  funext n e
  cases e with
  | recv p => cases p with | mk src dst msg => cases msg <;> rfl
  | _ => rfl

end Examples.Explore.PaxosMutant
