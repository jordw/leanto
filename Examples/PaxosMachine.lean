import Leanto
import Examples.Explore.Paxos

/-!
# Paxos as a machine for `leanto check`

`Examples.Paxos.step` (the protocol itself, unchanged) in a bounded model for
`leanto check` (`Leanto.Machine`), on the explorer's own state and events
(`Examples.Explore.Paxos`): the set of every packet sent, any of which may
be delivered again, or never. The cfg bounds are the explorer's: `nodes`
acceptors (every node is an acceptor), the first `proposers` of them each
propose their own value once, and at most `timeouts` timeouts fire in all
(so ballots stay at rounds at most `timeouts + 1`).

The explorer walks an event list built per state; a machine has one fixed
input list, so `alphabet` lists every packet that can occur within the
bounds, and `packetsInAlphabet` is an invariant: a bound too small to hold
a packet the protocol sent fails the check rather than quietly narrowing
the model.

Canonical form: the explorer compares `sent` as a set (equal length and
every packet of one in the other), which is not lawful, so
`Machine.checkCertificate_sound`'s `LawfulBEq` cannot be had for the
explorer's state directly. This machine's state therefore stores:

* `sent` sorted and deduplicated (by an injective packet key), maintained
  by canonicalising after every explorer step (`ofExplore`); the
  explorer's own step functions only test membership in that list, so its
  order cannot affect what a step does;
* the nodes verbatim, in a list instead of an array: Paxos nodes hold no
  maps (that is Raft's per-peer maps), and their lists (`promises`,
  `acks`) are read order-sensitively by the protocol — `pickValue`'s
  tie-break and the duplicate/quorum checks — as well as by the
explorer's own `BEq Node`, so they stay exactly as they are;
* no hash fields from the explorer state; two redundant sum fingerprints
  (`nodesHash`, `sentHash`), recomputed from the other fields by `mkSt`,
  sit first so the derived-by-`decide` equality below rejects most
  unequal states on two `UInt64` compares.

Equality on the canonical state is structural (`decide (a = b)`, after the
fingerprints), hence lawful: equal states are structurally equal. This is
the same identification the explorer's set-style `BEq` made — two runs
reaching the same nodes and the same set of sent packets, in any order,
are one state — so the reachable-state count is unchanged.
`Examples.Paxos.step` itself is untouched; the wrapper only converts to
and from the explorer's state around its step, and the conversion
preserves every field its step reads.

Every result is about the bounded model only: these bounds, each proposer
proposing its own value once, and ballots within the rounds above.

The invariants and the specs they correspond to
(`Specs/Paxos.lean`, `proposals/PaxosTransitions.lean`):

* `agreement`: at most one value chosen (`Spec.agreement`, via the
  explorer's `agreement_iff`);
* `transitionSpecsHold`: no step broke `promiseMonotone`,
  `acceptRespectsPromise`, `promiseBinds`, `pickValueHighest`,
  `chosenFromQuorum` or `ballotsFresh` — or set a node's `chosen` value
  again (`chosenStable`, the node-local core of the explorer's
  `stableAgreement` transition property): a ghost list of the names a step
  broke, since a state invariant cannot see two states;
* `acceptedWithinPromise`: an accepted proposal's ballot is at or below the
  acceptor's promise (`AcceptedWithinPromise` as a state fact);
* `ballotsOwned`: a node's ballot carries its own id (`ballotsFresh` as a
  state fact);
* `promisesRecorded`: a promise in the network is still on the sender's
  books: the sender has promised at least its ballot (`promiseMonotone`
  and `promiseBinds` as one state fact);
* `packetsInAlphabet`: every sent packet is in the input alphabet.

The bounds are the explorer's complete 3-node, 1-proposer, 0-timeout
model (ballots at round 1 only; with no timeouts, every state is settled,
as in `settled` below): the larger complete models (2 proposers, or any
timeout) have far more states and would not be lane-sized, so `cfg` is
kept there and its state count is cross-checked against the explorer's
in `tests/machine/paxos.sh`.

The certificate is discharged at the end of this file
(`paxosAgreement_certified`, by `native_decide`: compiler-trusted, like
the other machines'), and `paxosAgreement_invariants` lifts it to every
reachable state of the bounded model.
-/

namespace Examples.PaxosMachine
open Leanto
open Examples.Paxos
open Examples.Explore.Paxos

deriving instance DecidableEq for Examples.Paxos.Ballot
deriving instance DecidableEq for Examples.Paxos.Phase
deriving instance DecidableEq for Examples.Paxos.Msg
deriving instance DecidableEq for Examples.Paxos.Packet
deriving instance DecidableEq for Examples.Paxos.Node
deriving instance DecidableEq for Ev

/-- The bounded model: the explorer's own bounds, named here so the input
alphabet and the explorer cross-check (`tests/machine/paxos.sh`) use the
same numbers. -/
def cfg : Examples.Explore.Paxos.Config := { nodes := 3, proposers := 1, timeouts := 0 }

/-! ## The canonical state -/

/-- The machine's state: a canonical, structural form of
`Examples.Explore.Paxos.State` (see the module doc). `sent` is sorted and
deduplicated; `nodesHash`/`sentHash` are redundant fingerprints
recomputed by `mkSt` (they are fields, so structural equality includes
them, but canonical states always carry the recomputed values). -/
structure St where
  nodesHash : UInt64
  sentHash : UInt64
  nodes : List Node
  sent : List Packet
  timeouts : Nat
  lapses : List String := []
  deriving DecidableEq

/-- Hash from the fingerprints and timeouts only (as the explorer's own
`State` hash does): `BEq`-equal states agree on those fields, so this is
consistent with equality, and hashing the whole state on every search
lookup would re-hash every node's strings for no gain. -/
instance : Hashable St :=
  ⟨fun s => mixHash (mixHash s.nodesHash s.sentHash) (hash s.timeouts)⟩

/-- Structural equality, fingerprints first so unequal states usually
disagree on the first compare. -/
instance instBEqSt : BEq St :=
  ⟨fun a b => a.nodesHash == b.nodesHash && a.sentHash == b.sentHash && decide (a = b)⟩

/-- Structural equality is lawful, which (with the fingerprints checked
first) is exactly the `LawfulBEq` the certificate theorem needs. -/
instance : LawfulBEq St where
  eq_of_beq h := by
    rename_i a b
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
  rfl := by
    intro a
    show (a.nodesHash == a.nodesHash && a.sentHash == a.sentHash &&
      decide (a = a)) = true
    simp

/-- Build a canonical state, computing the fingerprints from the rest. -/
def mkSt (nodes : List Node) (sent : List Packet) (timeouts : Nat)
    (lapses : List String := []) : St :=
  { nodesHash := (nodes.zipIdx).foldl (fun h p => h + nodeHash p.2 p.1) 0,
    sentHash := sent.foldl (fun h p => h + hash p) 0,
    nodes, sent, timeouts, lapses }

/-- An injective key for a string, as naturals (length first, then the
characters), for sorting packets. -/
def strKey (s : String) : List Nat := s.toList.length :: s.toList.map Char.toNat

/-- An injective key for a ballot: round, then node. -/
def ballotKey (b : Ballot) : List Nat := [b.round, b.node]

/-- An injective key for an accepted report: a tag, then the ballot, then
the (length-prefixed) value. -/
def acceptedKey : Option (Ballot × Value) → List Nat
  | none => [0]
  | some (b, v) => 1 :: ballotKey b ++ strKey v

/-- An injective key for a message: a tag, then the fields in order, with
string payloads length-prefixed so the encoding parses back
unambiguously. Two packets share a key only if they are the same packet,
so sorting by key and deduplicating gives a canonical representative of
the packet set. -/
def msgKey : Msg → List Nat
  | .prepare b => [0] ++ ballotKey b
  | .promise b acc => [1] ++ ballotKey b ++ acceptedKey acc
  | .nack b p => [2] ++ ballotKey b ++ ballotKey p
  | .accept b v => [3] ++ ballotKey b ++ strKey v
  | .accepted b => [4] ++ ballotKey b
  | .decided v => [5] ++ strKey v

/-- An injective key for a packet (see `msgKey`). -/
def packetKey (p : Packet) : List Nat := p.src :: p.dst :: msgKey p.msg

/-- Deduplicate a list by full `BEq` (never by key alone), keeping first
occurrences. -/
def dedupList [BEq α] : List α → List α
  | [] => []
  | x :: xs => x :: (dedupList xs).filter (fun y => !(x == y))

/-- The canonical form of a packet list: sorted by `packetKey`,
deduplicated by full `==`. -/
def canonPackets (ps : List Packet) : List Packet :=
  dedupList (((ps.map fun p => (packetKey p, p)).mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd)

/-- The explorer's state for a canonical state. The hash fields are the
canonical state's fingerprints: `mkSt` computes exactly the explorer's
own (order-independent) sums, and the explorer's step never reads them
(it only maintains them), so carrying them over is both exact for
canonical states and free — recomputing them on every step tried was
the certificate's main cost. -/
def toExplore (s : St) : State :=
  { nodes := s.nodes.toArray, sent := s.sent, timeouts := s.timeouts,
    sentHash := s.sentHash, nodesHash := s.nodesHash }

/-- The canonical state for an explorer's state. -/
def ofExplore (s : State) (lapses : List String := []) : St :=
  mkSt s.nodes.toList (canonPackets s.sent) s.timeouts lapses

/-- `AcceptedWithinPromise` (`proposals/PaxosTransitions.lean`) as a Bool:
an accepted proposal's ballot is promised at or above. -/
def acceptedWithin (n : Node) : Bool :=
  match n.accepted with
  | none => true
  | some (b, _) =>
    match n.promised with
    | some p => b.le p
    | none => false

/-- The `pickValueHighest` condition (`proposals/PaxosTransitions.lean`):
`v` is the proposer's own value and no promise reports an accepted
proposal, or `v` is the value accepted at the highest ballot reported. -/
def pickHighestOk (own v : Value) (ps : List (NodeId × Option (Ballot × Value))) : Bool :=
  (v == own && ps.all (fun p => p.2.isNone)) ||
  ps.any fun p => match p.2 with
    | some (b, w) => w == v && ps.all fun q => match q.2 with
      | some (b', _) => b'.le b
      | none => true
    | none => false

/-- Which of `PaxosTransitions`' specs the step of `n` on `e` (sending
`out`, reaching `n'`) broke. The event is the protocol's own, so
`chosenFromQuorum` can tell a `decided` delivery from a quorum. -/
def lapsesOf (n n' : Node) (e : Event) (out : List Packet) : List String :=
  (match n.promised with
   | none => []
   | some p =>
     match n'.promised with
     | some p' => if p.le p' then [] else ["promiseMonotone"]
     | none => ["promiseMonotone"]) ++
  (if acceptedWithin n && !acceptedWithin n' then ["acceptRespectsPromise"] else []) ++
  (if out.all fun q => match q.msg with
      | .promise b acc => n'.promised == some b && n'.accepted == acc
      | _ => true
    then [] else ["promiseBinds"]) ++
  (match n.phase, n'.phase with
   | .accepting _, .accepting _ => []
   | _, .accepting v =>
     if pickHighestOk (n'.proposal.getD "") v n'.promises then [] else ["pickValueHighest"]
   | _, _ => []) ++
  (match n.chosen, n'.chosen with
   | none, some v =>
     let byDecided := match e with
       | .recv p => match p.msg with
         | .decided w => w == v
         | _ => false
       | _ => false
     let byQuorum := match n.phase with
       | .accepting w => w == v && quorum n ≤ n'.acks.length
       | _ => false
     if byDecided || byQuorum then [] else ["chosenFromQuorum"]
   | some v, w =>
     if w == some v then [] else ["chosenStable"]
   | _, _ => []) ++
  (if n.ballot.node == n.id then
     let fresh := n'.id == n.id && n'.ballot.node == n.id &&
       n.ballot.round ≤ n'.ballot.round &&
       (n'.ballot == n.ballot || n.ballot.round < n'.ballot.round)
     if fresh then [] else ["ballotsFresh"]
   else [])

/-- The node an explorer event runs at, and the protocol event it is. -/
def atEvent : Ev → NodeId × Event
  | .propose i => (i, .propose (ownValue i))
  | .timeout i => (i, .timeout)
  | .deliver p => (p.dst, .recv p)

/-- Whether the explorer's `events` lists `e` at `s`, as a direct
predicate (the same conditions, without building the event list for
every input tried). A delivery is enabled once its packet was sent; a
proposal at a proposer that has not proposed and not chosen; a timeout
in the preparing or accepting phase while the timeout budget lasts. -/
def enabled (cfg : Examples.Explore.Paxos.Config) (s : State) : Ev → Bool
  | .propose i => i < cfg.proposers && match s.nodes[i]? with
      | some n => n.proposal.isNone && n.chosen.isNone
      | none => false
  | .timeout i => s.timeouts < cfg.timeouts && match s.nodes[i]? with
      | some n => match n.phase with
        | .preparing => true
        | .accepting _ => true
        | _ => false
      | none => false
  | .deliver p => s.sent.contains p

/-- `Explore.Paxos.step` with the real protocol step, recording the
transition specs it broke. An event is enabled when `enabled` holds
(when the explorer's `events` lists it). The explorer steps on the
reconstructed state and the result is canonicalised, so every reachable
machine state is in canonical form. -/
def stepSt (cfg : Examples.Explore.Paxos.Config) (stepFn : Node → Event → Node × List Packet := Examples.Paxos.step)
    (s : St) (e : Ev) : Option St :=
  let core := toExplore s
  if !enabled cfg core e then none
  else
    let core' := Examples.Explore.Paxos.step stepFn core e
    let (i, pe) := atEvent e
    let lapses := match core.nodes[i]?, core'.nodes[i]? with
      | some n, some n' => lapsesOf n n' pe (stepFn n pe).2
      | _, _ => []
    some (ofExplore core' (s.lapses ++ lapses.filter (!s.lapses.contains ·)))

/-- Every ballot within the bounds: rounds 1 to `timeouts + 1` (a proposer
starts at round 1, each timeout at that node adds one), at a proposer's id. -/
def ballots (cfg : Examples.Explore.Paxos.Config) : List Ballot :=
  ((List.range (cfg.timeouts + 1)).map (· + 1)).flatMap fun r =>
    (List.range cfg.proposers).map fun i => ({ round := r, node := i } : Ballot)

/-- Every accepted report a promise can carry within the bounds. -/
def acceptedReports (cfg : Examples.Explore.Paxos.Config) : List (Option (Ballot × Value)) :=
  none :: (ballots cfg).flatMap fun b =>
    (List.range cfg.proposers).map fun i => some (b, ownValue i)

/-- Every packet that can be sent within the bounds, between any two
nodes (a node broadcasts to itself too: `peers` includes it). -/
def alphabet (cfg : Examples.Explore.Paxos.Config) : List Packet :=
  let ballots := ballots cfg
  let acceptedReports := acceptedReports cfg
  let ids := List.range cfg.nodes
  let values := (List.range cfg.proposers).map ownValue
  ids.flatMap fun a => ids.flatMap fun b =>
    (ballots.map fun t => ({ src := a, dst := b, msg := .prepare t } : Packet)) ++
    (ballots.flatMap fun t => acceptedReports.map fun acc =>
      ({ src := a, dst := b, msg := .promise t acc } : Packet)) ++
    (ballots.flatMap fun t => ballots.map fun p =>
      ({ src := a, dst := b, msg := .nack t p } : Packet)) ++
    (ballots.flatMap fun t => values.map fun v =>
      ({ src := a, dst := b, msg := .accept t v } : Packet)) ++
    (ballots.map fun t => ({ src := a, dst := b, msg := .accepted t } : Packet)) ++
    (values.map fun v => ({ src := a, dst := b, msg := .decided v } : Packet))

/-- The bounded input list: every proposer proposes, every node may time
out, and every packet of the alphabet may be delivered (enabled once it
is sent). -/
def inputs (cfg : Examples.Explore.Paxos.Config) : List Ev :=
  (List.range cfg.proposers).map .propose ++
  (List.range cfg.nodes).map .timeout ++
  (alphabet cfg).map .deliver

/-! ## Invariants -/

/-- `alpha` is `alphabet cfg`, passed in so partial application computes it once. -/
def packetsInAlphabet (alpha : List Packet) (s : St) : Bool := s.sent.all alpha.contains

def agreementInv (s : St) : Bool := agreement (toExplore s)

def transitionSpecsHold (s : St) : Bool := s.lapses.isEmpty

def acceptedWithinAll (s : St) : Bool := s.nodes.all acceptedWithin

def ballotsOwned (s : St) : Bool :=
  s.nodes.all fun n => n.ballot.node == n.id

/-- A promise in the network: its sender has promised at least its ballot. -/
def promisesRecorded (s : St) : Bool :=
  s.sent.all fun p =>
    match p.msg, s.nodes[p.src]? with
    | .promise b _, some sender =>
      match sender.promised with
      | some cur => b.le cur
      | none => false
    | _, _ => true

/-! ## Printing (a trace is JSON: states and inputs as the explorer prints them) -/

structure NodeV where
  id : Nat
  ballot : String
  promised : String
  accepted : String
  proposal : String
  phase : String
  promises : List Nat
  acks : List Nat
  chosen : String
  deriving EncodeJson

structure StV where
  nodes : List NodeV
  sent : List String
  timeouts : Nat
  lapses : List String
  deriving EncodeJson

def view (s : St) : StV :=
  { nodes := s.nodes.map fun n =>
      { id := n.id, ballot := showBallot n.ballot,
        promised := showOpt showBallot n.promised, accepted := showAcc n.accepted,
        proposal := showOpt id n.proposal, phase := showPhase n.phase,
        promises := n.promises.reverse.map (·.1), acks := n.acks.reverse,
        chosen := showOpt id n.chosen },
    sent := s.sent.map showPacket,
    timeouts := s.timeouts, lapses := s.lapses }

instance : EncodeJson St := ⟨fun s => encodeJson (view s), false⟩
instance : EncodeJson Ev := ⟨fun e => EncodeJson.str (showEv e), false⟩

/-- The invariants of the machine for bounds `c`. -/
def invariantsOf (c : Examples.Explore.Paxos.Config) : List (MachineInvariant St) :=
  let alpha := alphabet c
  [ ⟨"agreement", agreementInv⟩,
    ⟨"transitionSpecsHold", transitionSpecsHold⟩,
    ⟨"packetsInAlphabet", packetsInAlphabet alpha⟩,
    ⟨"acceptedWithinPromise", acceptedWithinAll⟩,
    ⟨"ballotsOwned", ballotsOwned⟩,
    ⟨"promisesRecorded", promisesRecorded⟩]

/-- Paxos (`Examples.Paxos.step`) in the bounded model `cfg`, with every
packet ever sent deliverable at any time. Bounded model: only these inputs
and these bounds. -/
@[leanto_machine] def paxosAgreement : Machine St Ev where
  init := ofExplore (State.init cfg)
  step := stepSt cfg
  inputs := inputs cfg
  invariants := invariantsOf cfg
  settled s := s.timeouts == cfg.timeouts

/-- The certificate, discharged by `native_decide`: this trusts the Lean
compiler (a generated `…._native.native_decide.ax_…` axiom), unlike leanto's
kernel-checked proofs. It says the breadth-first search's visited set
(`paxosAgreement.bfs.visitedList`, recomputed here) contains the initial
state, satisfies every invariant, and is closed under `stepSt` for every
input in the bounded list — so by `Machine.checkCertificate_sound` every
invariant holds on every reachable state of the bounded model. -/
theorem paxosAgreement_certified : paxosAgreement.certified = true := by native_decide

/-- Every invariant on every reachable state of the bounded model
(3 nodes, 1 proposer, 0 timeouts; inputs from `paxosAgreement.inputs`
only). -/
theorem paxosAgreement_invariants (s : St) (hr : paxosAgreement.Reachable s) :
    paxosAgreement.AllInvariants s :=
  paxosAgreement.invariant_of_certified paxosAgreement_certified hr

end Examples.PaxosMachine
