import Examples.RaftMachine
import Std.Data.HashMap
import Std.Data.HashSet

/-!
Does the canonical Raft machine (`Examples.RaftMachine`) behave like the
model's own machine (`Examples.Model.Raft`)? Checked exhaustively at the
machine's bounds (`tests/machine/canon.sh` runs this file; it throws on any
mismatch, and every number it prints is computed here).

The model's complete search is run here with the model's own `events`,
`step`, `BEq` (sets for `sent`/`elections`, maps by value) and `Hashable`.
The canonical machine's search is its own `bfs.visitedList`. Then:

* `toModel (ofModel s) == s` for every model-reachable `s`, under the
  model's `BEq`, and `ofModel (toModel (ofModel s)) = ofModel s`;
* `ofModel` is injective on the model's visited set (distinct states up
  to the model's `BEq` have distinct canonical states) and its image is
  exactly the machine's visited set;
* at every model state `s`, the inputs the machine enables at
  `ofModel s` are exactly the model's `events s`, and for each one the
  machine's step is `ofModel` of the model's step;
* `electionSafe (ofModel s) = Model.Raft.electionSafety s`.
-/

open Examples.RaftMachine

def verify {E St Ev : Type} [Inhabited E] [BEq E] [Hashable E] [BEq St] [Hashable St] [BEq Ev]
    (init : E) (events : E → List Ev) (stepE : E → Ev → E)
    (f : E → St) (g : St → E) (mStep : St → Ev → Option St) (inputs : List Ev)
    (mVisited : List St) (invAgree : E → St → Bool) : IO String := do
  let fail {α} (msg : String) : IO α := throw (IO.userError msg)
  -- the model's complete search
  let mut idx : Std.HashMap E Nat := {}
  let mut vis : Array E := #[]
  idx := idx.insert init 0
  vis := vis.push init
  let mut i := 0
  let mut modelTransitions := 0
  while i < vis.size do
    let s := vis[i]!
    for e in events s do
      modelTransitions := modelTransitions + 1
      let s' := stepE s e
      if !idx.contains s' then
        idx := idx.insert s' vis.size
        vis := vis.push s'
    i := i + 1
  -- the images
  let mut image : Std.HashSet St := {}
  for s in vis do image := image.insert (f s)
  if image.size != vis.size then
    fail s!"ofModel is not injective on the model's visited set: {vis.size} states, {image.size} images"
  if mVisited.length != vis.size then
    fail s!"machine visited {mVisited.length} states, model {vis.size}"
  for m in mVisited do
    unless image.contains m do fail "a machine state is not the image of a model state"
  -- per state
  let mut checked := 0
  for s in vis do
    let c := f s
    unless g c == s do fail "toModel (ofModel s) != s under the model's BEq"
    unless f (g c) == c do fail "ofModel (toModel (ofModel s)) != ofModel s"
    unless invAgree s c do fail "the invariant on St disagrees with the model's"
    let evs := events s
    for e in evs do
      unless inputs.contains e do fail "a model event is outside the machine's inputs"
    let enabled := inputs.filter fun e => (mStep c e).isSome
    unless enabled.all evs.contains && evs.all enabled.contains do
      fail "the machine's enabled inputs differ from the model's events"
    for e in evs do
      match mStep c e with
      | some c' =>
        unless c' == f (stepE s e) do fail "the machine's step is not ofModel of the model's step"
        unless image.contains c' do fail "a machine step leaves the visited set"
      | none => fail "unreachable"
    checked := checked + evs.length
  return s!"{vis.size} states, {modelTransitions} model transitions ({checked} compared with the machine's step); ofModel is a bijection from the model's visited set onto the machine's"

#eval show IO Unit from do
  let r ← verify (E := Examples.Model.Raft.State)
    (Examples.Model.Raft.State.init cfg)
    (Examples.Model.Raft.events cfg)
    (Examples.Model.Raft.step Examples.Raft.step)
    (fun s => ofModel s) toModel stepSt inputs
    raftElection.bfs.visitedList
    (fun s c => Examples.Model.Raft.electionSafety s == electionSafe c)
  IO.println s!"raft canonical machine: {r}"
