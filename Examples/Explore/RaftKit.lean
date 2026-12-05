import Leanto.Explore.Core
import Examples.Explore.Raft
import Examples.RaftKit

/-!
# Exploring Raft under an assumption kit

`Examples.Explore.Raft` explores the network `Specs/Raft.lean` describes
(every packet ever sent stays deliverable). This model takes the environment
as a parameter, an `Examples.RaftKit.Faults`, so the same properties can be
checked under the declared fault set, under stronger ones and under weakened
ones:

* the network is a set of sent packets when duplication and reordering are
  both allowed (as in the spec), a multiset of packets in flight when only
  reordering is (a delivery uses one up), and per-link FIFO queues
  otherwise (only a link's oldest packet can be delivered; with loss it can
  also be dropped, with duplication delivered and kept);
* with misdelivery, a deliverable packet can also go to any other node;
* with crashes, a node restarts with its persistent state, or, when the
  kit allows it, with `currentTerm` 0, `votedFor` none, an empty log, or as
  it was before its latest step (`sendBeforeSync`). Each loss is the worst
  case of its fault, so a property that survives it survives the fault.

Forgery is not explored (any packet at all could arrive); the host monitor
(`Examples.RaftKit.Audit`) still checks it. Loss on its own never matters to
a safety property, which only looks at what did happen; it matters here only
on FIFO links, where it lets later packets overtake.

`report` runs the safety properties under each fault set and prints which
assumptions they depend on, with the shortest run that breaks each one.
-/

namespace Examples.Explore.RaftKit
open Leanto.Explore
open Examples.Raft Examples.RaftKit
open Examples.Explore.Raft (showMsg showNode showLog)

deriving instance Hashable for Persistent

structure Config where
  nodes : Nat := 3
  timeouts : Nat := 2
  heartbeats : Nat := 0
  requests : Nat := 0
  restarts : Nat := 0
  deriving Repr

structure State where
  nodes : Array Node
  /-- The network, kept in a canonical order (see `State.send`). -/
  net : List Packet := []
  /-- Per node, its persistent state before its latest step (only kept when
  `sendBeforeSync` is allowed; empty otherwise). -/
  previous : Array Persistent := #[]
  timeouts : Nat := 0
  heartbeats : Nat := 0
  requests : Nat := 0
  restarts : Nat := 0
  /-- Ghost: every election won, as (term, leader), sorted, no duplicates. -/
  elections : List (Term × NodeId) := []
  deriving Inhabited

instance : Hashable State where
  hash s := hash (s.nodes.toList, s.net, s.previous.toList,
    (s.timeouts, s.heartbeats, s.requests, s.restarts), s.elections)

instance : BEq State where
  beq s t := s.nodes == t.nodes && s.net == t.net && s.previous == t.previous && s.timeouts == t.timeouts &&
    s.heartbeats == t.heartbeats && s.requests == t.requests && s.restarts == t.restarts &&
    s.elections == t.elections

/-- How a restart comes back. -/
inductive Restore where
  | exact
  | loseTerm
  | loseVote
  | loseLog
  | stale
  deriving BEq

inductive Ev where
  | timeout (i : NodeId)
  | heartbeat (i : NodeId)
  | request (i : NodeId) (cmd : String)
  | restart (i : NodeId) (how : Restore)
  /-- Deliver `p` to `to` (its destination unless misdelivered); `keep`: it
  stays in the network (a duplicate). In a set network it always stays. -/
  | deliver (p : Packet) (to : NodeId) (keep : Bool)
  | drop (p : Packet)

/-- The network is a set: every packet ever sent stays deliverable. -/
def setNet (f : Faults) : Bool := f.duplication && f.reordering

def linkKey (p : Packet) : Nat × Nat := (p.src, p.dst)

def lexLt (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Insert in the canonical order: for a set or a multiset, ascending by
hash (a set without repeats); for FIFO links, grouped by link, each link in
sending order. -/
def insertNet (f : Faults) (p : Packet) : List Packet → List Packet
  | [] => [p]
  | q :: qs =>
    if f.reordering then
      if setNet f && q == p then q :: qs
      else if hash p < hash q then p :: q :: qs
      else q :: insertNet f p qs
    else if lexLt (linkKey p) (linkKey q) then p :: q :: qs
    else q :: insertNet f p qs

def eraseOne (p : Packet) : List Packet → List Packet
  | [] => []
  | q :: qs => if q == p then qs else q :: eraseOne p qs

/-- The packets that can be delivered next. -/
def deliverable (f : Faults) (net : List Packet) : List Packet :=
  if f.reordering then net.eraseDups
  else net.foldr (fun p acc => p :: acc.filter (linkKey · != linkKey p)) []

def State.init (f : Faults) (cfg : Config) : State :=
  let ids := List.range cfg.nodes
  let nodes := (ids.map fun i => Node.init i (ids.filter (· != i))).toArray
  { nodes, previous := if f.sendBeforeSync then nodes.map Node.persistent else #[] }

def State.setNode (f : Faults) (s : State) (i : NodeId) (n n' : Node) : State :=
  let s := { s with nodes := s.nodes.set! i n',
                    previous := if f.sendBeforeSync then s.previous.set! i n.persistent else s.previous }
  if n'.role == .leader && (n.role != .leader || n.currentTerm != n'.currentTerm)
     && !s.elections.contains (n'.currentTerm, i)
  then { s with elections := insertElection (n'.currentTerm, i) s.elections } else s
where
  insertElection (e : Term × NodeId) : List (Term × NodeId) → List (Term × NodeId)
    | [] => [e]
    | x :: xs => if lexLt e x then e :: x :: xs else x :: insertElection e xs

def State.apply (f : Faults) (s : State) (i : NodeId) (e : Event) : State :=
  match s.nodes[i]? with
  | some n =>
    let (n', out) := step n e
    let s := s.setNode f i n n'
    { s with net := out.foldl (fun net p => insertNet f p net) s.net }
  | none => s

def restores (f : Faults) : List Restore :=
  [.exact] ++ (if f.loseTerm then [.loseTerm] else []) ++ (if f.loseVote then [.loseVote] else []) ++
    (if f.loseLog then [.loseLog] else []) ++ (if f.sendBeforeSync then [.stale] else [])

def events (f : Faults) (cfg : Config) (s : State) : List Ev := Id.run do
  let mut evs := []
  for i in (List.range s.nodes.size).reverse do
    let n := s.nodes[i]!
    if f.crash && s.restarts < cfg.restarts then
      evs := (restores f).map (.restart i) ++ evs
    if n.role == .leader then
      if s.requests < cfg.requests then evs := .request i s!"c{s.requests}" :: evs
      if s.heartbeats < cfg.heartbeats then evs := .heartbeat i :: evs
    else if s.timeouts < cfg.timeouts then evs := .timeout i :: evs
  let ps := deliverable f s.net
  let set := setNet f
  let mut net := []
  for p in ps do
    net := net ++ [Ev.deliver p p.dst false]
    if f.duplication && !set then net := net ++ [Ev.deliver p p.dst true]
    if f.misdelivery then
      for j in List.range s.nodes.size do
        if j != p.dst then net := net ++ [Ev.deliver p j false]
    if f.loss && !f.reordering then net := net ++ [Ev.drop p]
  return evs ++ net

def restored (s : State) (i : NodeId) (n : Node) : Restore → Persistent
  | .exact => n.persistent
  | .loseTerm => { n.persistent with currentTerm := 0 }
  | .loseVote => { n.persistent with votedFor := none }
  | .loseLog => { n.persistent with log := #[] }
  | .stale => s.previous.getD i n.persistent

def kstep (f : Faults) (s : State) : Ev → State
  | .timeout i => { s.apply f i .electionTimeout with timeouts := s.timeouts + 1 }
  | .heartbeat i => { s.apply f i .heartbeat with heartbeats := s.heartbeats + 1 }
  | .request i cmd => { s.apply f i (.clientRequest cmd) with requests := s.requests + 1 }
  | .restart i how =>
    match s.nodes[i]? with
    | some n =>
      let ps := restored s i n how
      let s := { s.setNode f i n (Node.recover n.id n.peers ps) with restarts := s.restarts + 1 }
      { s with previous := if f.sendBeforeSync then s.previous.set! i ps else s.previous }
    | none => s
  | .deliver p to keep =>
    -- in a set network every packet stays deliverable
    let s := if keep || setNet f then s else { s with net := eraseOne p s.net }
    s.apply f to (.recv p)
  | .drop p => { s with net := eraseOne p s.net }

/-! ## Printing -/

def showRestore : Restore → String
  | .exact => ""
  | .loseTerm => " losing currentTerm"
  | .loseVote => " losing votedFor"
  | .loseLog => " losing its log"
  | .stale => " as before its last step"

def showEv : Ev → String
  | .timeout i => s!"n{i} election timeout"
  | .heartbeat i => s!"n{i} heartbeat"
  | .request i c => s!"n{i} client request {c}"
  | .restart i how => s!"n{i} restarts{showRestore how}"
  | .deliver p to keep =>
    let where_ := if to == p.dst then s!"n{p.src}→n{p.dst}" else s!"n{p.src}→n{p.dst} MISDELIVERED to n{to}"
    s!"deliver {where_} {showMsg p.msg}{if keep then " (copy kept)" else ""}"
  | .drop p => s!"drop n{p.src}→n{p.dst} {showMsg p.msg}"

def showState (s : State) : List String :=
  s.nodes.toList.map showNode ++
    if s.elections.isEmpty then [] else
      ["elections: " ++ ", ".intercalate (s.elections.map fun (t, l) => s!"t{t} n{l}")]

def note (s : State) (_ : Ev) (s' : State) : String :=
  let new := s'.net.filter (!s.net.contains ·)
  if new.isEmpty then "" else "sends " ++ ", ".intercalate (new.map fun p => s!"n{p.dst}: {showMsg p.msg}")

def model (f : Faults) (cfg : Config) (label : String) : Model State Ev where
  name := s!"raft under {label} (nodes {cfg.nodes}, timeouts {cfg.timeouts}, heartbeats {cfg.heartbeats}, " ++
    s!"requests {cfg.requests}, restarts {cfg.restarts})"
  init := [State.init f cfg]
  events := events f cfg
  step := kstep f
  showEvent := showEv
  showState := showState
  note := note

/-! ## Properties -/

def electionSafety (s : State) : Bool :=
  s.elections.all fun (t, l) => s.elections.all fun (t', l') => t != t' || l == l'

def logMatching (s : State) : Bool :=
  s.nodes.all fun a => s.nodes.all fun b =>
    let common := (List.range (min a.log.size b.log.size + 1)).filter
      fun i => i > 0 && termAt a.log i == termAt b.log i
    match common.getLast? with
    | some i => a.log.extract 0 i == b.log.extract 0 i
    | none => true

def stateMachineSafety (s : State) : Bool :=
  s.nodes.all fun a => s.nodes.all fun b => isPrefix a.committed b.committed || isPrefix b.committed a.committed

def someLeader (s : State) : Bool := s.nodes.any (·.role == .leader)
def someCommitted (s : State) : Bool := s.nodes.any (·.commitIndex > 0)

/-- The safety properties, and whether `Proofs/` proves them (for `Faults.spec`). -/
def safety : List (Property State Ev × String × Bool) := [
  (.ofState "electionSafety" electionSafety, "at most one leader per term, ever (ghost history)", true),
  (.ofState "logMatching" logMatching, "logs agreeing on an entry's index and term agree up to it", false),
  (.ofState "stateMachineSafety" stateMachineSafety, "committed logs are prefixes of each other", false)]

def properties : List (Check State Ev) :=
  safety.map (fun (p, d, _) => { property := p, kind := .invariant, doc := d }) ++ [
  .reachable "someLeader" someLeader "some node is leader",
  .reachable "someCommitted" someCommitted "some node has committed an entry"]

/-! ## The assumption report -/

/-- The fault sets the report checks, with a label: the declared one, stronger
ones, and each single weakening the explorer can model. -/
def variants : List (String × Faults) :=
  [("declared (Faults.spec)", Faults.spec),
   ("stronger: no faults", Faults.none),
   ("stronger: FIFO, at most once", { Faults.spec with duplication := false, reordering := false })] ++
  ([Fault.misdelivery, .loseTerm, .loseVote, .loseLog, .sendBeforeSync].map fun k =>
    (s!"weaker: + {k.name}", Faults.spec.set k true))

structure Cell where
  /-- The shortest violating run, if any. -/
  run : Option (Trace State Ev)
  stats : Stats

def cellText (c : Cell) : String :=
  match c.run with
  | some t => s!"FAILS in {t.length}"
  | none => if c.stats.complete then "holds" else "holds (bound)"

def pad (s : String) (n : Nat) : String := s ++ "".pushn ' ' (n - s.length)

/-- Check every safety property under `f`: one search for any failure first;
only if there is one, a search per property for its shortest run. -/
def checkAll (f : Faults) (cfg : Config) (label : String) (lim : Limits) : IO (List Cell) := do
  let m := model f cfg label
  let ok (s : State) := safety.all fun (p, _, _) => p.init s
  let (t, st) ← bfs m lim { goalInit := (!ok ·), goal := fun _ _ s' => !ok s' }
  if t.isNone then return safety.map fun _ => { run := none, stats := st }
  safety.mapM fun (p, _, _) => do
    let (t, st) ← bfs m lim { goalInit := (!p.init ·), goal := fun s e s' => !p.step s e s' }
    return { run := t, stats := st }

def report (cfg : Config) (lim : Limits) (runs : Bool) : IO String := do
  let mut out := s!"Raft assumption report (nodes {cfg.nodes}, timeouts {cfg.timeouts}, " ++
    s!"heartbeats {cfg.heartbeats}, requests {cfg.requests}, restarts {cfg.restarts})\n\n"
  out := out ++ s!"declared: Faults.spec allows {", ".intercalate Faults.spec.names}, nothing else\n"
  out := out ++ "  (what Specs/Raft.lean's Step relation allows: Proofs/RaftKit.lean, env_of_reachable)\n"
  out := out ++ "  proved under it and every stronger set: electionSafety (electionSafety_under)\n\n"
  let w := 32
  out := out ++ pad "environment" w ++ String.join (safety.map fun (p, _, _) => pad p.name 20) ++ "\n"
  let mut results : Array (String × Faults × List Cell) := #[]
  for (label, f) in variants do
    let cells ← checkAll f cfg label lim
    results := results.push (label, f, cells)
    out := out ++ pad label w ++ String.join (cells.map fun c => pad (cellText c) 20) ++ "\n"
  out := out ++ "\n\"FAILS in n\": the shortest run that breaks it has n steps; \"holds\": every reachable state\n"
  out := out ++ "explored; \"holds (bound)\": a --depth or --max-states limit cut the search.\n\n"
  -- which assumptions the properties depend on
  out := out ++ "Assumptions the properties depend on (within these bounds):\n"
  let mut none := true
  for (_, f, cells) in results do
    if f.le Faults.spec then continue
    let broken := (safety.zip cells).filterMap fun ((p, _, _), c) => c.run.map fun t => s!"{p.name} ({t.length} steps)"
    let k := Fault.all.find? fun k => f.allows k && !Faults.spec.allows k
    if let some k := k then
      if broken.isEmpty then
        out := out ++ s!"  {k.assumption}: nothing broke without it within these bounds\n"
      else
        none := false
        out := out ++ s!"  {k.assumption}: without it, {", ".intercalate broken} fails\n"
  if none then out := out ++ "  none found\n"
  out := out ++ "Allowed by the declaration (the properties hold with them): " ++
    ", ".intercalate Faults.spec.names ++ "\n"
  out := out ++ "Not explored: forgery (any packet could arrive); the host monitor checks it.\n"
  if runs then
    for (label, f, cells) in results do
      for ((p, _, _), c) in safety.zip cells do
        if let some t := c.run then
          let m := model f cfg label
          let query := s!"violates {p.name}"
          let verdict := s!"VIOLATED: {p.name} fails after {t.length} steps (shortest run)"
          let r : Report := { model := m.name, query, verdict, found := true, trace := traceLines m t,
                              stats := c.stats, limits := lim }
          out := out ++ "\n" ++ r.render
  return out

end Examples.Explore.RaftKit
