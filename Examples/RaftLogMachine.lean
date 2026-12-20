import Leanto
import Examples.RaftMachine

/-!
# Raft log replication as a machine for `leanto check`, with symmetry reduction

`Examples.Raft.step` (unchanged) in a bounded model over 3 nodes with
election timeouts and client requests: logs are no longer
empty, so the log-replication facts are exercised. The canonical state,
the conversion to and from the explorer's state (`Examples.Explore.Raft`),
and the node-level transition-spec lapses are `Examples.RaftMachine`'s,
reused; this file generalises the bounds, the packet alphabet and the
host inputs to the larger model, adds the log invariants, and declares
a symmetry reduction by permutation of the node ids.

**Bounds (the tagged machine `raftLog`).** 3 nodes, at most 2 election
timeouts in all, 1 client request, no restarts and no dedicated
heartbeat tick. Terms stay at or below 2, logs at or below 1 entry,
and the single client command is `c0`. `AppendEntries` replication is
exercised throughout: a new leader sends it (empty entries until a
request lands — a heartbeat in all but the host tick), a client
request appends and replicates, and a failed reply retries from a
lower `nextIndex`. What the bounds spend instead of a heartbeat tick
is the second election timeout: with it, a stale candidate can stand
after `c0` has committed, which is what makes `leaderCompleteness`
and `grantRequiresUpToDate` bite. At the same bounds plus one
heartbeat tick, the plain machine has 74,698 states (exactly the
explorer's complete run for that model) and the symmetry-reduced
search 12,456; those bounds are tagged as `raftLogHeartbeat` below
(audited at run time — the symmetry proof is for the bounds above)
and its parallel check takes roughly half a minute on a many-core
box, where the sequential check did not finish in 15 minutes;
enlarging any bound multiplies the state space and the
packet alphabet (see `alphabetLog`). The plain machine at the tagged
bounds is cross-checked against the explorer's complete search in
`tests/machine/RaftLogAnswers.lean`, which prints every number.

**Symmetry.** Raft's nodes are fully symmetric: no node id is special
(there is no ballot ordered by node id, as in Paxos, and no node
proposes its own value), so every permutation of the node ids commutes
with the step. `canonLog` picks, among the six permuted images of a
state, the one with the least order (by fingerprint, then `keyLog`); `symAudit` lists all
six permutations, and `leanto check` verifies on every visited state of
the quotient that each commutes with the step, preserves the
invariants and `settled`, and leaves `canonLog` unchanged. That audit
is a run-time check on the visited states, not a proof of
`Machine.IsSymmetry`; the reduction's soundness is
`Machine.symmetric_certificate_sound` under that hypothesis, as in
`Examples.PaxosSymmetric`. Liveness is not declared here (a machine
with `canon` refuses it).

**Invariants** (all about this bounded model only), extending
`Examples.RaftMachine`'s:

* `electionSafety`, `leaderHasQuorumVotes`, `grantedVotesRecorded`,
  `candidatesVoteForThemselves`, `packetsInAlphabet`: as before
  (`packetsInAlphabet` now against `alphabetLog`);
* `logMatching`: two logs agreeing on an entry's index and term agree
  up to it (the explorer's property, on canonical nodes);
* `stateMachineSafety`: committed logs are prefixes of each other;
* `commitWithinLog`: no node commits past the end of its log;
* `leaderCompleteness`: no step elected a leader whose log did not
  contain every node's committed prefix from before the step (a ghost
  lapse, recorded at the election, as `Examples.Raft.Cluster.observe`
  checks it);
* `grantRequiresUpToDate`: no step granted a vote to a candidate whose
  log was not at least as up to date as the voter's (a ghost lapse;
  `proposals/RaftTransitions.lean`);
* `transitionSpecsHold`: no step broke `termMonotone`, `voteStable`,
  `leaderNeedsQuorum`, `leaderAppendOnly` or `commitMonotone`
  (`Examples.RaftMachine.lapsesOf`).

Which of the previously vacuous facts become meaningful at these
bounds: `leaderAppendOnly` and `commitMonotone` now step over
non-empty logs (a leader appends `c0`, followers merge it and advance
their commit index), and `grantRequiresUpToDate` compares real logs
(a candidate may be missing `c0`). `leaderCompleteness` is only
statable once an entry can be committed before an election, which
these bounds already allow (commit `c0` under the first leader, then
the second timeout elects the next). What stays unexercised:
more than one entry per log (so a leader overwriting a conflicting
entry after failed `appendEntries` rounds, and commitment of an
earlier term's entry by counting, are not reached), and restarts.

There is no `native_decide` certificate theorem here, as in
`Examples.PaxosSymmetric`: the quotient's certificate is the
hash-based one `leanto check` re-checks (`checkCertificateFast`), and
a list-based `certifiedBy` proof would be quadratic in the visited
set. The theorems `Machine.invariant_of_certifiedBy` would need a
proved `IsSymmetry`, which the run-time `symAudit` stands in for.
(In `Examples.RaftLogSymmetry`, `raftLog_isSymmetryOnFast` now proves
that symmetry for the fingerprint-first `canonLogFast`, and `raftLog` names it in `provedSymmetry`: `leanto
check` validates the theorem and skips the runtime audit for this
machine, printing `symmetry proved: …`.)
-/

namespace Examples.RaftLogMachine
open Leanto
open Examples.Raft
open Examples.Explore.Raft
open Examples.RaftMachine

abbrev Cfg := Examples.Explore.Raft.Config

/-! ## Entry sequences and the packet alphabet, generalised to the bounds -/

/-- Every sequence of distinct entries the given commands and terms can
form, of length at most `cfg.requests` (each command is requested once). -/
def entrySeqsUpTo (es : List Entry) : Nat → List (List Entry)
  | 0 => [[]]
  | n + 1 => [] :: (es.flatMap fun e => (entrySeqsUpTo (es.filter (· != e)) n).map (e :: ·))

/-- The log-entry sequences a leader can hold within the bounds:
commands in request order (`c0`, then `c1`, …), terms non-decreasing
and at least 1, length at most the number of requests. The alphabet is
generated from these sequences; a packet the protocol can send outside
it fails `packetsInAlphabet` rather than quietly narrowing the model. -/
def entrySeqs (cfg : Cfg) : List (List Entry) :=
  let es := (List.range cfg.requests).flatMap fun k =>
    (List.range cfg.timeouts).map fun t => ({ term := t + 1, cmd := s!"c{k}" } : Entry)
  ((entrySeqsUpTo es cfg.requests).filter fun (s : List Entry) =>
    (s.zipWith (fun (a b : Entry) => decide (a.term ≤ b.term)) s.tail).all id &&
    (s.zipWith (fun (a b : Entry) => decide (a.cmd < b.cmd)) s.tail).all id)

/-- Every packet that can be sent within the bounds `cfg`: between any two
nodes, at terms `1 … cfg.timeouts` (a message's term is its sender's, and
every sender that sends has stood for election or received a message of
term at least 1), request-vote log summaries from a log of at most
`cfg.requests` entries (empty logs have last term 0), and `appendEntries`
from a plausible leader log suffix whose entry terms do not exceed the
leader's term. This is a superset of the packets `Examples.Raft.step`
can send within the bounds; a packet outside it fails
`packetsInAlphabet` rather than quietly narrowing the model (the
per-packet predicate `packetOKLog` below states the same conditions). -/
def alphabetLog (cfg : Cfg) : List Packet :=
  let ids := List.range cfg.nodes
  let terms := (List.range cfg.timeouts).map (· + 1)
  let idxs := List.range (cfg.requests + 1)
  ids.flatMap fun a => (ids.filter (· != a)).flatMap fun b =>
    terms.flatMap fun t =>
      (idxs.flatMap fun li =>
        (if li == 0 then [0] else terms).map fun lt =>
          ({ src := a, dst := b, msg := .requestVote t li lt } : Packet)) ++
      [{ src := a, dst := b, msg := .vote t true },
       { src := a, dst := b, msg := .vote t false }] ++
      (idxs.flatMap fun prev =>
        (if prev == 0 then [0] else (List.range t).map (· + 1)).flatMap fun pt =>
          (entrySeqs cfg).flatMap fun es =>
            if prev + es.length ≤ cfg.requests then
              (List.range (prev + es.length + 1)).map fun c =>
                { src := a, dst := b,
                  msg := .appendEntries t prev pt es.toArray c }
            else []) ++
      (idxs.flatMap fun i =>
        [{ src := a, dst := b, msg := .appendReply t true i },
         { src := a, dst := b, msg := .appendReply t false i }])

/-- The bounded input list: every host event at every node (requests for
each command the bounds allow, each enabled only in its turn) and the
delivery of every packet of the alphabet (enabled once sent). -/
def inputsLog (cfg : Cfg) : List Ev :=
  ((List.range cfg.nodes).flatMap fun i =>
    [.timeout i, .heartbeat i, .restart i] ++
    (List.range cfg.requests).map fun k => .request i s!"c{k}") ++
  (alphabetLog cfg).map .deliver

/-! ## Packet order, without building keys

`Examples.RaftMachine.canonPackets` sorts by `packetKey` (a list of
naturals). `packetLeLog` is that order stated directly on packets, so
inserting a few new packets into an already-canonical `sent`, and
sorting a permuted `sent` in `mapStLog`, need no key lists. The
appendEntries case compares the flattened entry stream element by
element, with the commit index after the entries, exactly as the
flattened key does. -/

/-- Lexicographic `≤` on lists of naturals (the `packetKey` order). -/
def natListLeLog : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x < y || (x == y && natListLeLog xs ys)

/-- The flattened entry stream of an `appendEntries`: entries in order,
then the commit index. `as ≤ bs` in that stream's lex order. -/
def entryStreamLeLog : List Entry → List Entry → Nat → Nat → Bool
  | [], [], aC, bC => aC ≤ bC
  | [], b :: _, aC, _ => aC ≤ b.term
  | a :: _, [], _, bC => a.term < bC
  | a :: as, b :: bs, aC, bC =>
    if a.term != b.term then a.term < b.term
    else if a.cmd.length != b.cmd.length then a.cmd.length < b.cmd.length
    else if a.cmd != b.cmd then
      natListLeLog (a.cmd.toList.map Char.toNat) (b.cmd.toList.map Char.toNat)
    else entryStreamLeLog as bs aC bC

/-- `packetKey p ≤ packetKey q`, without building the keys. -/
def packetLeLog (p q : Packet) : Bool :=
  if p.src != q.src then p.src < q.src
  else if p.dst != q.dst then p.dst < q.dst
  else match p.msg, q.msg with
    | .requestVote t li lt, .requestVote t' li' lt' =>
      natListLeLog [t, li, lt] [t', li', lt']
    | .vote t g, .vote t' g' =>
      natListLeLog [t, if g then 1 else 0] [t', if g' then 1 else 0]
    | .appendEntries t pi pt es c, .appendEntries t' pi' pt' es' c' =>
      if [t, pi, pt, es.size] != [t', pi', pt', es'.size] then
        natListLeLog [t, pi, pt, es.size] [t', pi', pt', es'.size]
      else entryStreamLeLog es.toList es'.toList c c'
    | .appendReply t s i, .appendReply t' s' i' =>
      natListLeLog [t, if s then 1 else 0, i] [t', if s' then 1 else 0, i']
    | .requestVote .., _ => true
    | _, .requestVote .. => false
    | .vote .., _ => true
    | _, .vote .. => false
    | .appendEntries .., _ => true
    | _, .appendEntries .. => false

/-- Insert packets into a `packetKey`-sorted list, keeping it sorted and
deduplicated (the new packets are few: a step sends at most one per peer,
plus a reply). -/
def insertPacketsLog (ps : List Packet) : List Packet → List Packet
  | [] => ps
  | p :: rest =>
    let rec go : List Packet → List Packet
      | [] => [p]
      | q :: qs => if p == q then q :: qs
        else if packetLeLog p q then p :: q :: qs else q :: go qs
    insertPacketsLog (go ps) rest

/-- Sort and deduplicate by `packetLeLog` (the same list `canonPackets`
returns, by the definition of the order). -/
def sortPacketsLog (ps : List Packet) : List Packet :=
  let sorted := ps.mergeSort (fun a b => packetLeLog a b)
  let rec dedup : List Packet → List Packet
    | [] => []
    | [p] => [p]
    | p :: q :: rest => if p == q then dedup (q :: rest) else p :: dedup (q :: rest)
  dedup sorted

/-- The entries `n` has committed, for a canonical node. -/
def committedC (n : CNode) : Array Entry := n.log.extract 0 n.commitIndex

/-! ## The step, with the remaining transition lapses -/

/-- The node an event runs at, for `Examples.RaftMachine.target`'s events
plus heartbeats and requests. -/
def targetLog : Ev → Option NodeId
  | .timeout i | .heartbeat i | .request i _ | .restart i => some i
  | .deliver p => some p.dst

/-- `leaderCompleteness` broken by the step on node `i`: it became leader
of a new term without every committed prefix of the before-state
(`Examples.Raft.Cluster.observe`'s condition, per node). -/
def completenessLapseLog (s : St) (n n' : Node) : List String :=
  if n'.role == .leader && (n.role != .leader || n.currentTerm != n'.currentTerm) &&
      !(s.nodes.all fun b => isPrefix (committedC b) n'.log)
  then ["leaderCompleteness"] else []

/-- `grantRequiresUpToDate` broken by this step's outgoing packets: a vote
was granted to a candidate whose announced log is behind the voter's
(`proposals/RaftTransitions.lean`, on the pre-step voter `n`). Any step
function is audited the same way, which is what the mutant machine
below is caught by. -/
def grantLapseLog (n : Node) (out : List Packet) : Ev → List String
  | .deliver p =>
    match p.msg with
    | .requestVote t li lt =>
      if out.any (fun q => match q.msg with
          | .vote _ true =>
            !(n.currentTerm ≤ t &&
              (n.lastTerm < lt || (n.lastTerm == lt && n.lastIndex ≤ li)))
          | _ => false)
      then ["grantRequiresUpToDate"] else []
    | _ => []
  | _ => []

/-- Whether the explorer enables `e` at the canonical state `s`, read off
the canonical fields (the same conditions as `Examples.Explore.Raft.events`,
checked before stepping, so the thousands of not-yet-sent deliveries in
the alphabet are refused cheaply). A `request` is enabled only for the
next command, `c{requests used}`, only at a leader, and only while its
budget lasts; timeouts only at non-leaders. -/
def enabledLog (cfg : Cfg) (s : St) : Ev → Bool
  | .timeout i => s.timeouts < cfg.timeouts &&
      (match s.nodes[i]? with | some n => n.role != .leader | none => false)
  | .heartbeat i => s.heartbeats < cfg.heartbeats &&
      (match s.nodes[i]? with | some n => n.role == .leader | none => false)
  | .request i cmd => s.requests < cfg.requests && cmd == s!"c{s.requests}" &&
      (match s.nodes[i]? with | some n => n.role == .leader | none => false)
  | .restart i => s.restarts < cfg.restarts && s.nodes[i]?.isSome
  | .deliver p => s.sent.contains p

/-- One step in the bounds `cfg`, on the canonical state directly: only
the target node is converted to the explorer's node and back (the other
nodes, and the already-canonical `sent`/`elections`, are updated in
place), which is `Explore.Raft.step`'s step on the reconstructed state
(`tests/machine/RaftLogAnswers.lean` checks the two agree on every
explorer transition). The budgets count the host events; the ghost
`lapses` record every transition spec the step broke (`lapsesOf`,
`completenessLapseLog`, `grantLapseLog`). -/
def stepLog (cfg : Cfg) (stepFn : Node → Event → Node × List Packet)
    (s : St) (e : Ev) : Option St :=
  if !enabledLog cfg s e then none
  else match targetLog e, s.nodes[(targetLog e).getD 0]? with
    | _, none => none
    | some i, some nC =>
      let n := nodeOfC nC
      let (n', out) := match e with
        | .restart _ => (n.restart, [])
        | .timeout _ => stepFn n .electionTimeout
        | .heartbeat _ => stepFn n .heartbeat
        | .request _ cmd => stepFn n (.clientRequest cmd)
        | .deliver p => stepFn n (.recv p)
      let newLapses := lapsesOf n n' ++ grantLapseLog n out e ++
        completenessLapseLog s n n'
      let elections' := if n'.role == .leader &&
          (n.role != .leader || n.currentTerm != n'.currentTerm)
        then canonElections ((n'.currentTerm, i) :: s.elections) else s.elections
      let (timeouts', heartbeats', requests', restarts') := match e with
        | .timeout _ => (s.timeouts + 1, s.heartbeats, s.requests, s.restarts)
        | .heartbeat _ => (s.timeouts, s.heartbeats + 1, s.requests, s.restarts)
        | .request _ _ => (s.timeouts, s.heartbeats, s.requests + 1, s.restarts)
        | .restart _ => (s.timeouts, s.heartbeats, s.requests, s.restarts + 1)
        | .deliver _ => (s.timeouts, s.heartbeats, s.requests, s.restarts)
      some (mkSt (s.nodes.set i (cnodeOf n')) (insertPacketsLog s.sent out)
        timeouts' heartbeats' requests' restarts' elections'
        (s.lapses ++ newLapses.filter (!s.lapses.contains ·)))
    | none, _ => none

/-! ## Invariants -/

/-- A plausible entry sequence within the bounds (see `entrySeqs`):
commands `c0`, `c1`, … in order, terms non-decreasing within the term
bound. Stated per packet so the invariant does not rebuild the whole
alphabet list on every state it checks. -/
def entrySeqOKLog (cfg : Cfg) (es : List Entry) : Bool :=
  let cmds := (List.range cfg.requests).map fun k => s!"c{k}"
  es.all (fun e => 1 ≤ e.term && e.term ≤ cfg.timeouts && cmds.contains e.cmd) &&
  (es.zipWith (fun (a b : Entry) => decide (a.term ≤ b.term)) es.tail).all id &&
  (es.zipWith (fun (a b : Entry) => decide (a.cmd < b.cmd)) es.tail).all id

/-- Whether `p` is in the packet alphabet for `cfg`, as a predicate
(matching `alphabetLog`'s generation conditions field by field). -/
def packetOKLog (cfg : Cfg) (p : Packet) : Bool :=
  let termOK := 1 ≤ p.msg.term && p.msg.term ≤ cfg.timeouts
  p.src < cfg.nodes && p.dst < cfg.nodes && p.src != p.dst && termOK &&
  match p.msg with
  | .requestVote _ li lt =>
      li ≤ cfg.requests && (li == 0 && lt == 0 || 1 ≤ lt && lt ≤ cfg.timeouts)
  | .vote _ _ => true
  | .appendEntries t prev pt es c =>
      prev + es.size ≤ cfg.requests && c ≤ prev + es.size &&
      (prev == 0 && pt == 0 || 1 ≤ pt && pt ≤ t) && entrySeqOKLog cfg es.toList
  | .appendReply _ _ i => i ≤ cfg.requests

def packetsInAlphabetLog (cfg : Cfg) (s : St) : Bool :=
  s.sent.all (packetOKLog cfg)

/-- Log matching, on canonical nodes (the explorer's property). -/
def logMatchingC (s : St) : Bool :=
  s.nodes.all fun a => s.nodes.all fun b =>
    let common := (List.range (min a.log.size b.log.size + 1)).filter
      fun i => i > 0 && termAt a.log i == termAt b.log i
    match common.getLast? with
    | some i => a.log.extract 0 i == b.log.extract 0 i
    | none => true

/-- State-machine safety: committed logs are prefixes of each other. -/
def stateMachineSafetyC (s : St) : Bool :=
  s.nodes.all fun a => s.nodes.all fun b =>
    isPrefix (committedC a) (committedC b) || isPrefix (committedC b) (committedC a)

/-- No node commits past the end of its log. -/
def commitWithinLogC (s : St) : Bool :=
  s.nodes.all fun n => n.commitIndex ≤ n.log.size

/-- No election lacked, in the new leader's log, an entry committed
before it (see `completenessLapseLog`). -/
def leaderCompleteC (s : St) : Bool := !s.lapses.contains "leaderCompleteness"

/-- No vote was granted to a candidate behind the voter's log
(see `grantLapseLog`). -/
def grantUpToDateC (s : St) : Bool := !s.lapses.contains "grantRequiresUpToDate"

def invariantsLog (cfg : Cfg) : List (MachineInvariant St) := [
  ⟨"electionSafety", electionSafe⟩,
  ⟨"logMatching", logMatchingC⟩,
  ⟨"stateMachineSafety", stateMachineSafetyC⟩,
  ⟨"leaderCompleteness", leaderCompleteC⟩,
  ⟨"grantRequiresUpToDate", grantUpToDateC⟩,
  ⟨"commitWithinLog", commitWithinLogC⟩,
  ⟨"transitionSpecsHold", transitionSpecsHold⟩,
  ⟨"leaderHasQuorumVotes", leaderHasQuorumVotes⟩,
  ⟨"grantedVotesRecorded", grantedVotesRecorded⟩,
  ⟨"candidatesVoteForThemselves", candidatesVoteForThemselves⟩,
  ⟨"packetsInAlphabet", packetsInAlphabetLog cfg⟩]

/-! ## Symmetry reduction by node permutation -/

/-- Every ordering of a list. -/
def permsLog : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (permsLog xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun k => p.take k ++ x :: p.drop k

/-- The image of node `i` under `π` (index ↦ image; beyond the list: itself). -/
def imgLog (π : List Nat) (i : Nat) : Nat := π.getD i i

/-- The pre-image of node `j` under `π` (`π.idxOf j`, as in Paxos). -/
def preLog (π : List Nat) (j : Nat) : Nat := π.idxOf j

def mapPacketLog (π : List Nat) (p : Packet) : Packet :=
  { src := imgLog π p.src, dst := imgLog π p.dst, msg := p.msg }

/-- The value at `key` in `peers`/`vals` (canonical per-peer lists). -/
def peerVal (peers : List Nat) (vals : List (Option Nat)) (k : Nat) : Option Nat :=
  match (peers.zip vals).find? (·.1 == k) with
  | some (_, v) => v
  | none => none

/-- The node, renamed. `peers` is every other id in increasing order, so
the renamed node's peers are the renamed ids re-sorted, with the
per-peer values carried to their renamed peers. -/
def mapNodeLog (π : List Nat) (n : CNode) : CNode :=
  let peers := (n.peers.map (imgLog π)).mergeSort (· ≤ ·)
  { n with
    id := imgLog π n.id,
    peers := peers,
    votedFor := n.votedFor.map (imgLog π),
    leader := n.leader.map (imgLog π),
    votes := n.votes.map (imgLog π),
    nextIndex := peers.map fun q => peerVal n.peers n.nextIndex (preLog π q),
    matchIndex := peers.map fun q => peerVal n.peers n.matchIndex (preLog π q) }

/-- A fresh canonical node (only the never-taken fallback in `mapStLog`). -/
def cnodeInitLog (i : Nat) (peers : List Nat) : CNode :=
  { id := i, peers := peers, currentTerm := 0, votedFor := none, log := #[], role := .follower,
    commitIndex := 0, leader := none, heard := false, votes := [], nextIndex := [], matchIndex := [] }

/-- The nodes and the network, renamed (node `k` becomes node `π k`), back
in canonical form (`mkSt`, `sortPacketsLog`, `canonElections`). Elections
rename their leader; counters and ghost lapses do not mention nodes. -/
def mapStLog (π : List Nat) (s : St) : St :=
  let total := s.nodes.length
  let fresh := (List.range total).map fun i => cnodeInitLog i ((List.range total).filter (· != i))
  mkSt ((List.range total).map fun j =>
      mapNodeLog π (s.nodes.getD (preLog π j) (fresh.getD j (cnodeInitLog j []))))
    (sortPacketsLog (s.sent.map (mapPacketLog π)))
    s.timeouts s.heartbeats s.requests s.restarts
    (canonElections (s.elections.map fun e => (e.1, imgLog π e.2)))
    s.lapses

/-- Host events rename their node; a request's command does not move. -/
def mapEvLog (π : List Nat) : Ev → Ev
  | .timeout i => .timeout (imgLog π i)
  | .heartbeat i => .heartbeat (imgLog π i)
  | .request i c => .request (imgLog π i) c
  | .restart i => .restart (imgLog π i)
  | .deliver p => .deliver (mapPacketLog π p)

/-! ## A structural encoding of states, for `canonLog`'s tie-break

`keyLog` below is a self-delimiting encoding of every field by lists of
naturals (length-prefixed lists and strings, tagged options/roles/
messages), ordered lexicographically. Its injectivity is proved in
`Examples.RaftLogSymmetry` (`PrefLog` and friends): each component
encoding is prefix-free, so a concatenation of fields decodes
uniquely, and the two fingerprints are fields of the encoding too, so
injectivity holds on every state, not only well-formed ones. This
replaces a pretty-printed `Repr` key, whose injectivity was not
kernel-provable. -/

/-- One natural, as a one-element list. -/
def eNatLog (n : Nat) : List Nat := [n]

/-- A list, length-prefixed, with each element encoded in turn. -/
def eListLog {α : Type} (e : α → List Nat) (l : List α) : List Nat :=
  l.length :: (l.map e).flatten

/-- A pair, componentwise. -/
def ePairLog {α β : Type} (ea : α → List Nat) (eb : β → List Nat)
    (p : α × β) : List Nat := ea p.1 ++ eb p.2

/-- An option: tag `0`, or tag `1` then the payload. -/
def eOptLog {α : Type} (e : α → List Nat) : Option α → List Nat
  | none => [0]
  | some a => 1 :: e a

/-- A boolean, as `0` or `1`. -/
def eBoolLog (b : Bool) : List Nat := [if b then 1 else 0]

/-- A role, as its tag. -/
def eRoleLog : Role → List Nat
  | .follower => [0]
  | .candidate => [1]
  | .leader => [2]

/-- A log entry: term, then the length-prefixed command (`entryKey`). -/
def eEntryLog (e : Entry) : List Nat := e.term :: strKey e.cmd

/-- A message: constructor tag, then the fields in order; an
`appendEntries` entry list is length-prefixed, so it ends where the
commit index begins. -/
def eMsgLog : Msg → List Nat
  | .requestVote t li lt => [0, t, li, lt]
  | .vote t g => [1, t, if g then 1 else 0]
  | .appendEntries t pi pt es c =>
      [2, t, pi, pt] ++ eListLog eEntryLog es.toList ++ [c]
  | .appendReply t s i => [3, t, if s then 1 else 0, i]

/-- A packet: endpoints, then its message. -/
def ePacketLog (p : Packet) : List Nat := p.src :: p.dst :: eMsgLog p.msg

/-- A canonical node's encoding: every field, in order. The `log` array
is encoded as its list, from which the array is recovered. -/
def eNodeLog (n : CNode) : List Nat :=
  eNatLog n.id ++ eListLog eNatLog n.peers ++ eNatLog n.currentTerm ++
  eOptLog eNatLog n.votedFor ++ eListLog eEntryLog n.log.toList ++
  eRoleLog n.role ++ eNatLog n.commitIndex ++ eOptLog eNatLog n.leader ++
  eBoolLog n.heard ++ eListLog eNatLog n.votes ++
  eListLog (eOptLog eNatLog) n.nextIndex ++
  eListLog (eOptLog eNatLog) n.matchIndex

/-- The tie-break key on states: a structural encoding of every field
(fingerprints included, as naturals), used only between distinct
states of equal fingerprints. It replaces the pretty-printed `Repr`
key, whose injectivity could not be proved (opaque, partial
pretty-printing); see `Examples.RaftLogSymmetry.keyLog_inj`. -/
def keyLog (s : St) : List Nat :=
  eNatLog s.nodesHash.toNat ++ eNatLog s.sentHash.toNat ++
  eListLog eNodeLog s.nodes ++ eListLog ePacketLog s.sent ++
  eNatLog s.timeouts ++ eNatLog s.heartbeats ++ eNatLog s.requests ++
  eNatLog s.restarts ++ eListLog (ePairLog eNatLog eNatLog) s.elections ++
  eListLog strKey s.lapses

/-- The permutations of all node ids, as full maps. -/
def groupLog (cfg : Cfg) : List (List Nat) := permsLog (List.range cfg.nodes)

/-- The image of `s` with the least order: by the state's two sum
fingerprints first (equal states have equal fingerprints, and they are
already fields of the state, so this avoids rehashing it), and only for
distinct states with equal fingerprints by `keyLog`. The same for every
state of an orbit, since the images of an orbit are the same set. -/
def canonLog (gs : List (List Nat)) (s : St) : St :=
  match gs.map (mapStLog · s) with
  | [] => s
  | c :: rest =>
    (rest.foldl (fun b x =>
      if x.nodesHash < b.nodesHash ||
          (x.nodesHash == b.nodesHash && x.sentHash < b.sentHash) ||
          (x.nodesHash == b.nodesHash && x.sentHash == b.sentHash &&
            !(x == b) && decide (keyLog x < keyLog b))
      then x else b) c)

/-- The renamed nodes of `mapStLog π s`, exactly as `mapStLog` builds
them (factored out so the fingerprint below is definitionally the
`nodesHash` `mkSt` computes over them). -/
def mappedNodesLog (π : List Nat) (s : St) : List CNode :=
  let total := s.nodes.length
  let fresh := (List.range total).map fun i => cnodeInitLog i ((List.range total).filter (· != i))
  (List.range total).map fun j =>
    mapNodeLog π (s.nodes.getD (preLog π j) (fresh.getD j (cnodeInitLog j [])))

/-- The `nodesHash` fingerprint of the permuted image, without
building the image state: `mkSt`'s fold over the renamed nodes. -/
def fpNodesLog (π : List Nat) (s : St) : UInt64 :=
  ((mappedNodesLog π s).zipIdx).foldl (fun h p => h + mixHash (hash p.2) (hash p.1)) 0

/-- The `sentHash` fingerprint of the permuted image, without
sorting it: the same sum over the renamed packets in their
original order (addition is order-insensitive, and on a
well-formed state the renamed packets are duplicate-free, so this
is the sum `mkSt` computes over the sorted list — proved in
`Examples.RaftLogSymmetry`). -/
def fpSentLog (π : List Nat) (s : St) : UInt64 :=
  (s.sent.map (mapPacketLog π)).foldl (fun h p => h + hash p) 0

/-- The fingerprint pair of a permuted image. -/
def fpPairLog (π : List Nat) (s : St) : UInt64 × UInt64 :=
  (fpNodesLog π s, fpSentLog π s)

/-- Lexicographic `<` on fingerprint pairs, the order `canonLog`'s
fold compares by first. -/
def fpLtLog (a b : UInt64 × UInt64) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- One fold step of `canonLogFast`: a candidate permutation whose
fingerprint loses outright is skipped without building its image;
only a fingerprint winner (or a fingerprint tie, where the
`keyLog` tie-break decides) is built. -/
def canonStepLogFast (s : St) (acc : (UInt64 × UInt64) × St) (π : List Nat) :
    (UInt64 × UInt64) × St :=
  let fp := fpPairLog π s
  if fpLtLog fp acc.1 then (fp, mapStLog π s)
  else if fp.1 == acc.1.1 && fp.2 == acc.1.2 then
    let img := mapStLog π s
    if !(img == acc.2) && decide (keyLog img < keyLog acc.2) then (fp, img) else acc
  else acc

/-- `canonLog` by fingerprint first: the same least image (proved
in `Examples.RaftLogSymmetry` on well-formed states), but only
fingerprint-winning images are built. -/
def canonLogFast (gs : List (List Nat)) (s : St) : St :=
  match gs with
  | [] => s
  | π0 :: rest =>
    (rest.foldl (canonStepLogFast s) ((fpPairLog π0 s), mapStLog π0 s)).2

/-! ## The mutant: voting without the up-to-date log check -/

/-- `onRequestVote` without the up-to-date condition: a voter grants to
any candidate of its term it has not voted against, however stale the
candidate's log. Deliberately broken; only the mutant machine below
uses it, to show what the invariants catch. -/
def onRequestVoteNoUpToDate (n : Node) (src : NodeId) (term : Term) :
    Node × List Packet :=
  let free := match n.votedFor with
    | none => true
    | some v => v == src
  if term == n.currentTerm && free then
    ({ n with votedFor := some src, heard := true }, [send n src (.vote n.currentTerm true)])
  else (n, [send n src (.vote n.currentTerm false)])

/-- `Examples.Raft.step` with `onRequestVoteNoUpToDate`. -/
def stepNoUpToDate (n : Node) : Event → Node × List Packet
  | .recv { src, msg, .. } =>
    let n := observeTerm n msg.term
    match msg with
    | .requestVote t _ _ => onRequestVoteNoUpToDate n src t
    | .vote t g => onVote n src t g
    | .appendEntries t pi pt es c => onAppendEntries n src t pi pt es c
    | .appendReply t s i => onAppendReply n src t s i
  | e => Examples.Raft.step n e

/-! ## The machines -/

/-- Raft with the protocol step `stepFn` in the bounds `cfg`, reduced by
every node permutation when `reduce`. `settled` is the timeout budget
spent, as in `Examples.RaftMachine`. -/
def machineLog (cfg : Cfg) (stepFn : Node → Event → Node × List Packet)
    (reduce : Bool) : Machine St Ev :=
  let gs := groupLog cfg
  { init := ofExplore (State.init cfg)
    step := stepLog cfg stepFn
    inputs := inputsLog cfg
    invariants := invariantsLog cfg
    settled := fun s => s.timeouts == cfg.timeouts
    canon := if reduce then some (canonLogFast gs) else none
    symAudit := if reduce then gs.map fun π => ⟨mapStLog π, mapEvLog π⟩ else [] }

/-- The lane bounds: 3 nodes, 2 timeouts, 1 request, no dedicated
heartbeat tick (the explorer model whose complete run is cross-checked
in `tests/machine/RaftLogAnswers.lean`). At the same bounds plus one
heartbeat the plain state count is 74,698 (the explorer's own number
for that model, `tests/explore/explore.txt`) and the symmetry-reduced
count 12,456, but the quotient search alone takes minutes there;
measured numbers are in the module doc. -/
def cfgLog : Cfg := { nodes := 3, timeouts := 2, heartbeats := 0, requests := 1 }

/-- Log replication under `leanto check`, symmetry-reduced by node
permutation. Every invariant of `invariantsLog` must hold; see the
module doc for the bounds. -/
@[leanto_machine] def raftLog : Machine St Ev :=
  { machineLog cfgLog Examples.Raft.step true with
    provedSymmetry := some "Examples.RaftLogSymmetry.raftLog_isSymmetryOnFast" }

/-- `raftLog` without the reduction, at the same bounds (for the
cross-check against the explorer and the reduced state count). -/
def raftLogPlain : Machine St Ev := machineLog cfgLog Examples.Raft.step false

/-- The tagged bounds plus one heartbeat tick: 3 nodes, 2 timeouts,
1 heartbeat, 1 request. The plain machine has 74,698 reachable
states (the explorer's complete run for this model) and the
symmetry-reduced search 12,456 (both recomputed by Lean in
`tests/machine/RaftLogHeartbeatAnswers.lean`, which the raftlog
lane compares the CLI's counts against). No proved symmetry is
named at these bounds (the proof in `Examples.RaftLogSymmetry` is
for `cfgLog`), so the runtime audit runs, in parallel; measured
with `leanto check` (parallel search and re-checks) the whole
machine takes roughly half a minute on a many-core box, where the
sequential check did not finish in 15 minutes. -/
def cfgLogH1 : Cfg := { nodes := 3, timeouts := 2, heartbeats := 1, requests := 1 }

/-- `raftLog` at the heartbeat bounds above, symmetry-reduced by node
permutation (audited at run time). -/
@[leanto_machine] def raftLogHeartbeat : Machine St Ev :=
  machineLog cfgLogH1 Examples.Raft.step true

/-- The same bounds with the voter forgetting the up-to-date log check
(`stepNoUpToDate`): `grantRequiresUpToDate` (and with it, in time,
`leaderCompleteness` or `electionSafety`) must fail, with the
counterexample lifted to a run of this machine. -/
@[leanto_mutant (of := raftLog) (fails := "grantRequiresUpToDate")] def raftLogNoUpToDate : Machine St Ev :=
  machineLog cfgLog stepNoUpToDate true

end Examples.RaftLogMachine
