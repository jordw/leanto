import Leanto
import Std.Data.HashMap
import Examples.Raft

/-!
# An assumption kit for Raft

A verified model is only as good as its assumptions about the world it runs
in. `Specs/Raft.lean` proves election safety for a cluster whose network may
lose, duplicate and reorder packets and whose nodes may crash and restart
keeping `currentTerm`, `votedFor` and `log`; it says so in prose. This module
says it as data, so that it can be checked from both sides:

* `Faults` is a set of environment faults, one flag per kind (`true`: the
  environment may commit it). `Faults.spec` is the set `Specs/Raft.lean`'s
  `Step` relation allows; `Proofs/RaftKit.lean` proves that the relational
  environment `Examples.RaftEnv.EnvStep Faults.spec` has exactly the runs of
  `Spec.Step`, and that election safety holds under every fault set at most
  as weak as `Faults.spec`.
* The explorer (`leanto-kit raft report`, `Examples.Explore.RaftKit`) checks
  the safety properties under `Faults.spec`, under stronger sets and under
  each single weakening, and prints the shortest run that breaks one.
* `Audit` is a monitor for the host: fed the events a host produced while
  running the generated `step` (packets sent and delivered, persistent state
  stored, restarts), it counts the faults the host actually committed and
  reports the first one the declared set forbids, together with the first
  safety violation the run reached. leanto generates it, so the host's
  harness (tests/ts/raftkit) runs the same monitor as Lean.

Clocks are not in `Faults`: the model fires election timeouts and heartbeats
at arbitrary times, so Raft's safety assumes nothing about clocks (its
liveness would, and is not modelled).
-/

namespace Examples.RaftKit
open Examples.Raft

/-- One kind of environment fault. -/
@[leanto] inductive Fault where
  /-- A packet is never delivered (a partition is loss on the links it cuts). -/
  | loss
  /-- A packet is delivered more than once. -/
  | duplication
  /-- Two packets of one link (same source and destination) arrive in the
  opposite order to the one they were sent in. -/
  | reordering
  /-- A packet is delivered to a node other than its destination. -/
  | misdelivery
  /-- A node receives a packet that no node's `step` produced, or one altered
  in transit. -/
  | forgery
  /-- A node crashes and restarts. -/
  | crash
  /-- A restart comes back with a different `currentTerm` from the one the
  node last had. -/
  | loseTerm
  /-- A restart comes back with a different `votedFor`. -/
  | loseVote
  /-- A restart comes back with a different `log`. -/
  | loseLog
  /-- A step's packets leave before its persistent state is stored, so a
  crash can bring the node back as it was before that step. -/
  | sendBeforeSync
  deriving BEq, Repr, Inhabited

/-- Every fault, in declaration order. -/
@[leanto] def Fault.all : List Fault :=
  [.loss, .duplication, .reordering, .misdelivery, .forgery, .crash, .loseTerm, .loseVote, .loseLog,
   .sendBeforeSync]

@[leanto] def Fault.name : Fault → String
  | .loss => "loss"
  | .duplication => "duplication"
  | .reordering => "reordering"
  | .misdelivery => "misdelivery"
  | .forgery => "forgery"
  | .crash => "crash"
  | .loseTerm => "loseTerm"
  | .loseVote => "loseVote"
  | .loseLog => "loseLog"
  | .sendBeforeSync => "sendBeforeSync"

/-- The assumption a fault's absence is, in words. -/
@[leanto] def Fault.assumption : Fault → String
  | .loss => "every packet is delivered at least once"
  | .duplication => "no packet is delivered twice"
  | .reordering => "each link delivers in sending order"
  | .misdelivery => "a packet reaches only its destination"
  | .forgery => "every packet delivered was sent, unaltered, by the node it names"
  | .crash => "nodes never crash"
  | .loseTerm => "a restart keeps currentTerm"
  | .loseVote => "a restart keeps votedFor"
  | .loseLog => "a restart keeps the log"
  | .sendBeforeSync => "a step's persistent state is stored before its packets are sent"

/-- Position of a fault in `Fault.all`. -/
def Fault.index : Fault → Nat
  | .loss => 0
  | .duplication => 1
  | .reordering => 2
  | .misdelivery => 3
  | .forgery => 4
  | .crash => 5
  | .loseTerm => 6
  | .loseVote => 7
  | .loseLog => 8
  | .sendBeforeSync => 9

/-- The faults an environment may commit (`true`: allowed). The fewer
allowed, the stronger the assumption about the environment. -/
@[leanto] structure Faults where
  loss : Bool
  duplication : Bool
  reordering : Bool
  misdelivery : Bool
  forgery : Bool
  crash : Bool
  loseTerm : Bool
  loseVote : Bool
  loseLog : Bool
  sendBeforeSync : Bool
  deriving BEq, Repr, Inhabited

@[leanto] def Faults.allows (f : Faults) : Fault → Bool
  | .loss => f.loss
  | .duplication => f.duplication
  | .reordering => f.reordering
  | .misdelivery => f.misdelivery
  | .forgery => f.forgery
  | .crash => f.crash
  | .loseTerm => f.loseTerm
  | .loseVote => f.loseVote
  | .loseLog => f.loseLog
  | .sendBeforeSync => f.sendBeforeSync

/-- `f` with fault `k` allowed (`b = true`) or forbidden. -/
@[leanto] def Faults.set (f : Faults) (k : Fault) (b : Bool) : Faults :=
  match k with
  | .loss => { f with loss := b }
  | .duplication => { f with duplication := b }
  | .reordering => { f with reordering := b }
  | .misdelivery => { f with misdelivery := b }
  | .forgery => { f with forgery := b }
  | .crash => { f with crash := b }
  | .loseTerm => { f with loseTerm := b }
  | .loseVote => { f with loseVote := b }
  | .loseLog => { f with loseLog := b }
  | .sendBeforeSync => { f with sendBeforeSync := b }

/-- Every fault `f` allows, `g` allows too: `f` is a stronger (or equal)
assumption than `g`. -/
@[leanto] def Faults.le (f g : Faults) : Bool := Fault.all.all fun k => !f.allows k || g.allows k

/-- A perfect environment: no faults at all. -/
@[leanto] def Faults.none : Faults :=
  { loss := false, duplication := false, reordering := false, misdelivery := false, forgery := false,
    crash := false, loseTerm := false, loseVote := false, loseLog := false, sendBeforeSync := false }

/-- What `Specs/Raft.lean`'s `Step` relation allows: any packet ever sent may
be delivered to its destination at any time, any number of times, or never;
any node may crash and restart with exactly its persistent state. Nothing
else: packets go only to their destination and are never forged, and a
restart loses no persistent write that a packet already depended on.
`Proofs/RaftKit.lean` checks this against the spec. -/
@[leanto] def Faults.spec : Faults :=
  { Faults.none with loss := true, duplication := true, reordering := true, crash := true }

/-- The faults `f` allows, by name. -/
@[leanto] def Faults.names (f : Faults) : List String :=
  -- not `(Fault.all.filter f.allows).map Fault.name`: pyright widens the
  -- filtered enum to `str` in the generated Python (docs/archive/findings-2026-11-27_2026-12-06.md 2026-12-04)
  Fault.all.filterMap fun k => if f.allows k then some k.name else Option.none

/-! ## Persistent state -/

/-- The state a node must keep across a crash. -/
@[leanto] structure Persistent where
  currentTerm : Term
  votedFor : Option NodeId
  log : Array Entry
  deriving BEq, Repr, Inhabited

@[leanto] def _root_.Examples.Raft.Node.persistent (n : Node) : Persistent :=
  { currentTerm := n.currentTerm, votedFor := n.votedFor, log := n.log }

/-- The node a host restarts from stored state: `Node.restart` without the
crashed node in memory (`recover_persistent` below). -/
@[leanto] def _root_.Examples.Raft.Node.recover (id : NodeId) (peers : List NodeId) (p : Persistent) : Node :=
  { Node.init id peers with currentTerm := p.currentTerm, votedFor := p.votedFor, log := p.log }

theorem recover_persistent (n : Node) : Node.recover n.id n.peers n.persistent = n.restart := rfl

/-! ## The host's trace -/

/-- What a host did, as its harness records it at the host's own interfaces
(the call to `step`, storage writes, the network's send and receive). -/
@[leanto] inductive HostEvent where
  /-- Node `node`'s `step` returned: its persistent state is now `state`, it
  is leader or not, has committed `commit` entries, and returned the packets
  `outbox`. (Not `out`: the Rust codec's buffer has that name, docs/archive/findings-2026-11-27_2026-12-06.md
  2026-12-04.) -/
  | stepped (node : NodeId) (state : Persistent) (leader : Bool) (commit : Nat) (outbox : List Packet)
  /-- The host's storage wrote `state` for `node`. -/
  | stored (node : NodeId) (state : Persistent)
  /-- The network accepted `packet` from `node`, as transmission `id`
  (transmissions count from 0). -/
  | sent (id : Nat) (node : NodeId) (packet : Packet)
  /-- The network handed `packet`, as transmission `id`, to `node`. -/
  | delivered (id : Nat) (node : NodeId) (packet : Packet)
  /-- `node` crashed and restarted with persistent state `state`. -/
  | restarted (node : NodeId) (state : Persistent)
  /-- The host says the network is drained: whatever was not delivered by now
  never will be (a run without this event never shows loss). -/
  | quiesced
  deriving Repr, Inhabited

deriving instance BEq for Msg
deriving instance BEq for Packet

/-- A fault the host committed that the declared set forbids. -/
@[leanto] structure Violation where
  /-- The event's position in the trace, from 0. -/
  index : Nat
  fault : Fault
  detail : String
  deriving Repr, Inhabited

/-- The monitor's state, after the events so far. -/
@[leanto] structure Audit where
  size : Nat
  declared : Faults
  /-- Events seen. -/
  events : Nat := 0
  /-- Transmissions so far (their ids are `0 … sentCount - 1`). -/
  sentCount : Nat := 0
  packets : Std.HashMap Nat Packet := {}
  deliveries : Std.HashMap Nat Nat := {}
  /-- Per link (source, destination): the highest transmission id delivered
  on it, plus one. -/
  linkTop : Std.HashMap (Nat × Nat) Nat := {}
  /-- Per node: the persistent state after its latest step, and before it. -/
  current : Array Persistent
  previous : Array Persistent
  /-- Per node: what its storage holds. -/
  stored : Array Persistent
  /-- Per node: packets its steps returned that the network has not taken yet. -/
  unsent : Array (List Packet)
  leading : Array Bool
  /-- How often the host committed each fault, in `Fault.all` order. -/
  counts : Array Nat
  /-- The first fault the declared set forbids. -/
  violation : Option Violation := none
  /-- Ghost history for the safety checks: every election, newest first. -/
  elections : List (Term × NodeId) := []
  /-- The longest committed log any node has had. -/
  committed : Array Entry := #[]
  /-- The first event after which a safety property failed, and which. -/
  broken : Option (Nat × String) := none
  deriving Inhabited

/-- A monitor for a cluster of `size` nodes (ids `0 … size - 1`) whose host
declares the faults `declared`. -/
@[leanto] def Audit.init (declared : Faults) (size : Nat) : Audit :=
  let nodes := (List.range size).toArray
  { size, declared, current := nodes.map fun _ => default, previous := nodes.map fun _ => default,
    stored := nodes.map fun _ => default, unsent := nodes.map fun _ => [],
    leading := nodes.map fun _ => false, counts := Fault.all.toArray.map fun _ => 0 }

/-- Record one occurrence of fault `k`. -/
def Audit.commit (a : Audit) (k : Fault) (detail : String) : Audit :=
  let a := { a with counts := a.counts.modify k.index (· + 1) }
  if a.declared.allows k || a.violation.isSome then a
  else { a with violation := some { index := a.events, fault := k, detail } }

def Audit.markBroken (a : Audit) (what : String) : Audit :=
  if a.broken.isSome then a else { a with broken := some (a.events, what) }

def showPacket (p : Packet) : String :=
  let kind := match p.msg with
    | .requestVote t .. => s!"requestVote t{t}"
    | .vote t g => s!"vote t{t} {if g then "yes" else "no"}"
    | .appendEntries t .. => s!"append t{t}"
    | .appendReply t s _ => s!"appendReply t{t} {if s then "ok" else "fail"}"
  s!"n{p.src}→n{p.dst} {kind}"

/-- Remove the first occurrence of `p`; `none` if there is none. (Not a
recursion through `Option.map`: the TypeScript backend leaves its temporary
untyped, docs/archive/findings-2026-11-27_2026-12-06.md 2026-12-04.) -/
def takeOne (p : Packet) (l : List Packet) : Option (List Packet) :=
  if l.contains p then some (l.erase p) else none

def Audit.onStepped (a : Audit) (i : NodeId) (st : Persistent) (leader : Bool) (commit : Nat)
    (out : List Packet) : Audit :=
  let a := if leader && (!a.leading.getD i false || (a.current.getD i default).currentTerm != st.currentTerm) then
      let a := if a.elections.any fun (t, j) => t == st.currentTerm && j != i then
        a.markBroken s!"electionSafety: two leaders in term {st.currentTerm}" else a
      { a with elections := (st.currentTerm, i) :: a.elections }
    else a
  let mine := st.log.extract 0 commit
  let a := if isPrefix mine a.committed then a
    else if isPrefix a.committed mine then { a with committed := mine }
    else a.markBroken s!"stateMachineSafety: n{i} committed a log that disagrees with another node's"
  { a with previous := a.previous.set! i (a.current.getD i default), current := a.current.set! i st,
           leading := a.leading.set! i leader, unsent := a.unsent.modify i (· ++ out) }

def Audit.onSent (a : Audit) (id : Nat) (i : NodeId) (p : Packet) : Audit :=
  -- `decide`, not `!=`: a shared Nat `BEq` instance would reach the map
  -- insertions below un-erased (docs/archive/findings-2026-11-27_2026-12-06.md 2026-12-04)
  let a := if decide (id ≠ a.sentCount) then a.commit .forgery s!"transmission {id} out of sequence (expected {a.sentCount})"
    else a
  let a := match takeOne p (a.unsent.getD i []) with
    | some rest => { a with unsent := a.unsent.set! i rest }
    | none => a.commit .forgery s!"n{i} sent {showPacket p}, which none of its steps returned"
  let a := if a.stored.getD i default == a.current.getD i default then a
    else a.commit .sendBeforeSync s!"n{i} sent {showPacket p} before storing its persistent state"
  { a with sentCount := a.sentCount + 1, packets := a.packets.insert id p, deliveries := a.deliveries.insert id 0 }

def Audit.onDelivered (a : Audit) (id : Nat) (i : NodeId) (p : Packet) : Audit :=
  let a := if i == p.dst then a else a.commit .misdelivery s!"{showPacket p} delivered to n{i}"
  match a.packets.get? id with
  | none => a.commit .forgery s!"{showPacket p} delivered to n{i} as transmission {id}, which was never sent"
  | some q =>
    if q != p then a.commit .forgery s!"transmission {id} was {showPacket q}, delivered as {showPacket p}"
    else
      let n := a.deliveries.getD id 0
      let a := if n > 0 then a.commit .duplication s!"{showPacket p} (transmission {id}) delivered again" else a
      let top := a.linkTop.getD (p.src, p.dst) 0
      let a := if id + 1 < top then
        a.commit .reordering s!"{showPacket p} (transmission {id}) delivered after transmission {top - 1}" else a
      { a with deliveries := a.deliveries.insert id (n + 1), linkTop := a.linkTop.insert (p.src, p.dst) (max top (id + 1)) }

def showVote : Option NodeId → String
  | some v => s!"n{v}"
  | none => "nobody"

/-- A restart is within the declaration if one of its two explanations is
(as `Examples.RaftEnv.Restorable` says): each field that differs from the
node's state was lost (`loseTerm`, `loseVote`, `loseLog`), or the node came
back as it was before its last step (`sendBeforeSync`). The faults of an
allowed explanation are counted; with none allowed, the lost fields are
reported. -/
def Audit.onRestarted (a : Audit) (i : NodeId) (st : Persistent) : Audit :=
  let a := a.commit .crash s!"n{i} crashed"
  let cur := a.current.getD i default
  let prev := a.previous.getD i default
  let lost : List (Fault × String) :=
    (if st.currentTerm == cur.currentTerm then []
     else [(.loseTerm, s!"n{i} restarted with term {st.currentTerm}, had {cur.currentTerm}")]) ++
    (if st.votedFor == cur.votedFor then []
     else [(.loseVote, s!"n{i} restarted having voted for {showVote st.votedFor}, had voted for {showVote cur.votedFor}")]) ++
    (if st.log == cur.log then []
     else [(.loseLog, s!"n{i} restarted with {st.log.size} log entries, had {cur.log.size}")])
  let a :=
    if lost.isEmpty then a
    -- `p.1`, not `fun (k, _)`: the TypeScript backend would declare the
    -- unused half (docs/archive/findings-2026-11-27_2026-12-06.md 2026-12-04)
    else if !(lost.all fun p => a.declared.allows p.1) && st == prev && a.declared.sendBeforeSync then
      a.commit .sendBeforeSync s!"n{i} restarted as it was before its last step"
    else lost.foldl (fun a (k, d) => a.commit k d) a
  { a with current := a.current.set! i st, previous := a.previous.set! i st, leading := a.leading.set! i false,
           unsent := a.unsent.set! i [] }

def Audit.onQuiesced (a : Audit) : Audit := Id.run do
  let mut a := a
  for k in [0:a.sentCount] do
    if a.deliveries.getD k 0 == 0 then
      a := a.commit .loss s!"transmission {k} ({(a.packets.get? k).map showPacket |>.getD "?"}) was never delivered"
  return a

/-- Feed the monitor one host event. -/
@[leanto] def Audit.step (a : Audit) (e : HostEvent) : Audit :=
  let a := match e with
    | .stepped i st leader commit out => a.onStepped i st leader commit out
    | .stored i st => { a with stored := a.stored.set! i st }
    | .sent id i p => a.onSent id i p
    | .delivered id i p => a.onDelivered id i p
    | .restarted i st => a.onRestarted i st
    | .quiesced => a.onQuiesced
  { a with events := a.events + 1 }

/-- Audit a whole trace. -/
@[leanto] def audit (declared : Faults) (size : Nat) (trace : List HostEvent) : Audit :=
  trace.foldl Audit.step (Audit.init declared size)

/-- How often the host committed each fault, by name, omitting faults it
never committed. -/
@[leanto] def Audit.observed (a : Audit) : List (String × Nat) :=
  (Fault.all.map fun k => (k.name, a.counts.getD k.index 0)).filter (·.2 > 0)

/-- The host stayed within the declared faults. -/
@[leanto] def Audit.conforms (a : Audit) : Bool := a.violation.isNone

end Examples.RaftKit
