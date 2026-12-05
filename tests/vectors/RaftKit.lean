import Leanto.Json
import Examples.RaftKit

/-! Conformance vectors for `Examples.RaftKit.audit`, the host monitor: host
traces built here in Lean, each committing one kind of fault (or none), and
Lean's audit of each under several declared fault sets. tests/ts/raftkit.test.ts
decodes each trace with the generated codec, audits it with the generated
monitor and must get exactly these results. The traces come from a tiny
host written below that runs `Examples.Raft.step`. -/

open Lean Leanto Examples.Raft Examples.RaftKit

deriving instance EncodeJson for Entry, Msg, Packet, Persistent, HostEvent

/-- A scripted host: three nodes, every transmission kept by id. -/
structure H where
  nodes : Array Node
  trace : Array HostEvent := #[]
  packets : Array Packet := #[]

def H.init : H :=
  let ids := List.range 3
  { nodes := (ids.map fun i => Node.init i (ids.filter (· != i))).toArray }

def H.emit (h : H) (e : HostEvent) : H := { h with trace := h.trace.push e }

/-- Node `i` steps on `e`; the host stores its persistent state then sends
(`sync := false`: sends first, stores after). -/
def H.run (h : H) (i : NodeId) (e : Event) (sync := true) : H := Id.run do
  let (n, out) := step h.nodes[i]! e
  let mut h := { h with nodes := h.nodes.set! i n }
  h := h.emit (.stepped i n.persistent (n.role == .leader) n.commitIndex out)
  if sync then h := h.emit (.stored i n.persistent)
  for p in out do
    h := { h.emit (.sent h.packets.size i p) with packets := h.packets.push p }
  if !sync then h := h.emit (.stored i n.persistent)
  return h

/-- Transmission `id` reaches `to` (its destination by default), possibly
altered by `change`. -/
def H.deliver (h : H) (k : Nat) (to : Option NodeId := none) (change : Packet → Packet := fun p => p) : H :=
  let p := change h.packets[k]!
  let i := to.getD p.dst
  (h.emit (.delivered k i p)).run i (.recv p)

/-- The newest transmission addressed to `dst` reaches it. -/
def H.deliverNewestTo (h : H) (dst : NodeId) : H :=
  match (List.range h.packets.size).reverse.find? (h.packets[·]!.dst == dst) with
  | some k => h.deliver k
  | none => h

def H.restart (h : H) (i : NodeId) (change : Persistent → Persistent := id) : H :=
  let n := h.nodes[i]!
  let ps := change n.persistent
  { h.emit (.restarted i ps) with nodes := h.nodes.set! i (Node.recover n.id n.peers ps) }

def H.quiesce (h : H) : H := h.emit .quiesced

/-- n0 times out and asks n1 and n2 (transmissions 0, 1); both vote
(2, 3); n0 becomes leader on the first vote and sends appends (4, 5). -/
def election : H := H.init.run 0 .electionTimeout |>.deliver 0 |>.deliver 1 |>.deliver 2

/-- Every packet delivered once, in order. -/
def clean : H := election.deliver 3 |>.deliver 4 |>.deliver 5 |>.deliver 6 |>.deliver 7 |>.quiesce

def cases : List (String × H) := [
  ("clean", clean),
  ("loss", election.quiesce),
  ("duplication", election.deliver 0 |>.quiesce),
  -- n0 times out twice: two requestVotes to n1 (0 and 2), delivered newest first
  ("reordering", H.init.run 0 .electionTimeout |>.run 0 .electionTimeout |>.deliver 2 |>.deliver 0),
  ("misdelivery", election.deliver 4 (to := some 2)),
  ("forgery", election.deliver 3 (change := fun p => { p with msg := .vote 7 true })),
  ("crash", election.restart 1),
  ("loseTerm", election.restart 1 (fun ps => { ps with currentTerm := 0 })),
  ("loseVote", election.restart 1 (fun ps => { ps with votedFor := none })),
  -- n1 gets an entry, then steps again (a heartbeat), so the empty log it
  -- comes back with is not just its state before its last step
  ("loseLog", (clean.run 0 (.clientRequest "c0")).deliverNewestTo 1 |>.run 0 .heartbeat |>.deliverNewestTo 1
    |>.restart 1 (fun ps => { ps with log := #[] })),
  ("sendBeforeSync", H.init.run 0 .electionTimeout (sync := false)),
  -- n1 comes back as before its vote: lost votedFor and term, or a stale store
  ("staleRestart", election.restart 1 (fun _ => default)),
  -- n0 and n1 both candidates of term 1; n2's vote for n1 also reaches n0:
  -- the monitor flags the misdelivery, then the two leaders it causes
  ("twoLeaders", (H.init.run 0 .electionTimeout |>.run 1 .electionTimeout).deliver 3 |>.deliver 4
    |>.deliver 4 (to := some 0))]

def declarations : List (String × Faults) :=
  [("spec", Faults.spec), ("none", Faults.none),
   ("spec+misdelivery", { Faults.spec with misdelivery := true }),
   ("spec+sendBeforeSync", { Faults.spec with sendBeforeSync := true })]

def nat (n : Nat) : Json := .str (toString n)

def auditJson (a : Audit) : Json :=
  Json.mkObj [
    ("violation", match a.violation with
      | some v => Json.mkObj [("index", nat v.index), ("fault", .str v.fault.name), ("detail", .str v.detail)]
      | none => .null),
    ("observed", .arr (a.observed.map fun (k, n) => Json.arr #[.str k, nat n]).toArray),
    ("broken", match a.broken with
      | some (i, what) => Json.arr #[nat i, .str what]
      | none => .null),
    ("conforms", .bool a.conforms)]

def main : IO UInt32 := do
  let mut out := #[]
  for (name, h) in cases do
    let trace := h.trace.toList
    -- each case must commit the fault it is named after
    let a := audit Faults.none 3 trace
    if !["clean", "twoLeaders", "staleRestart"].contains name && !(a.observed.any (·.1 == name)) then
      IO.eprintln s!"RaftKit vectors: case {name} does not commit {name}: {a.observed}"
      return 1
    out := out.push <| Json.mkObj [
      ("name", .str name), ("size", nat 3),
      ("trace", .arr (trace.map fun e => (Json.parse (encodeJson e)).toOption.getD .null).toArray),
      ("audits", Json.mkObj (declarations.map fun (d, f) => (d, auditJson (audit f 3 trace))))]
  IO.println (Json.arr out).pretty
  return 0
