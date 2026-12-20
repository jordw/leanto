import Examples.RaftMachine
import Std.Data.HashMap
import Std.Data.HashSet

/-!
Does the canonical Raft machine (`Examples.RaftMachine`) behave like the
explorer's own machine (`Examples.Explore.Raft`)? Checked exhaustively at the
machine's bounds (`tests/machine/canon.sh` runs this file; it throws on any
mismatch, and every number it prints is computed here).

The explorer's complete search is run here with the explorer's own `events`,
`step`, `BEq` (sets for `sent`/`elections`, maps by value) and `Hashable`.
The canonical machine's search is its own `bfs.visitedList`. Then:

* `toExplore (ofExplore s) == s` for every explorer-reachable `s`, under the
  explorer's `BEq`, and `ofExplore (toExplore (ofExplore s)) = ofExplore s`;
* `ofExplore` is injective on the explorer's visited set (distinct states up
  to the explorer's `BEq` have distinct canonical states) and its image is
  exactly the machine's visited set;
* at every explorer state `s`, the inputs the machine enables at
  `ofExplore s` are exactly the explorer's `events s`, and for each one the
  machine's step is `ofExplore` of the explorer's step;
* `electionSafe (ofExplore s) = Explore.Raft.electionSafety s`.
-/

open Examples.RaftMachine

def verify {E St Ev : Type} [Inhabited E] [BEq E] [Hashable E] [BEq St] [Hashable St] [BEq Ev]
    (init : E) (events : E → List Ev) (stepE : E → Ev → E)
    (f : E → St) (g : St → E) (mStep : St → Ev → Option St) (inputs : List Ev)
    (mVisited : List St) (invAgree : E → St → Bool) : IO String := do
  let fail {α} (msg : String) : IO α := throw (IO.userError msg)
  -- the explorer's complete search
  let mut idx : Std.HashMap E Nat := {}
  let mut vis : Array E := #[]
  idx := idx.insert init 0
  vis := vis.push init
  let mut i := 0
  let mut explorerTransitions := 0
  while i < vis.size do
    let s := vis[i]!
    for e in events s do
      explorerTransitions := explorerTransitions + 1
      let s' := stepE s e
      if !idx.contains s' then
        idx := idx.insert s' vis.size
        vis := vis.push s'
    i := i + 1
  -- the images
  let mut image : Std.HashSet St := {}
  for s in vis do image := image.insert (f s)
  if image.size != vis.size then
    fail s!"ofExplore is not injective on the explorer's visited set: {vis.size} states, {image.size} images"
  if mVisited.length != vis.size then
    fail s!"machine visited {mVisited.length} states, explorer {vis.size}"
  for m in mVisited do
    unless image.contains m do fail "a machine state is not the image of an explorer state"
  -- per state
  let mut checked := 0
  for s in vis do
    let c := f s
    unless g c == s do fail "toExplore (ofExplore s) != s under the explorer's BEq"
    unless f (g c) == c do fail "ofExplore (toExplore (ofExplore s)) != ofExplore s"
    unless invAgree s c do fail "the invariant on St disagrees with the explorer's"
    let evs := events s
    for e in evs do
      unless inputs.contains e do fail "an explorer event is outside the machine's inputs"
    let enabled := inputs.filter fun e => (mStep c e).isSome
    unless enabled.all evs.contains && evs.all enabled.contains do
      fail "the machine's enabled inputs differ from the explorer's events"
    for e in evs do
      match mStep c e with
      | some c' =>
        unless c' == f (stepE s e) do fail "the machine's step is not ofExplore of the explorer's step"
        unless image.contains c' do fail "a machine step leaves the visited set"
      | none => fail "unreachable"
    checked := checked + evs.length
  return s!"{vis.size} states, {explorerTransitions} explorer transitions ({checked} compared with the machine's step); ofExplore is a bijection from the explorer's visited set onto the machine's"

#eval show IO Unit from do
  let r ← verify (E := Examples.Explore.Raft.State)
    (Examples.Explore.Raft.State.init cfg)
    (Examples.Explore.Raft.events cfg)
    (Examples.Explore.Raft.step Examples.Raft.step)
    (fun s => ofExplore s) toExplore stepSt inputs
    raftElection.bfs.visitedList
    (fun s c => Examples.Explore.Raft.electionSafety s == electionSafe c)
  IO.println s!"raft canonical machine: {r}"
