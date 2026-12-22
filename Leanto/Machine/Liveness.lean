import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import Leanto.Json
import Leanto.JsonDecode
import Leanto.Workflow
import Leanto.Machine.Chunks
import Leanto.Machine.Trace

namespace Leanto

namespace Machine

variable {σ ι : Type} (m : Machine σ ι)

/-! ## Liveness under weak fairness (prototype)

Runs are the infinite paths of the bounded model, plus the finite paths
that end in a state enabling no input (those stutter forever). A run is
*fair* if it is weakly fair for every class in `fair`. `◇goal` /
`□(trigger → ◇goal)` fails iff a fair run avoids `goal` from a reachable
trigger state on forever: a *lasso* (stem, then a cycle repeated forever,
or a stop). Found by strongly connected components of the `¬goal` graph:
a component is fair iff it has an edge and, for each class, a state where
the class is disabled or an internal edge taking it (a closed walk can
cover all of it). Design: proposals/machine-liveness.md. -/

/-- A liveness counterexample in JSON (`EncodeJson`): `stem` runs from the
initial state (first `input` is `null`) to the state where the cycle
starts; `cycle` is the steps from there back to it (empty: the machine
stops there). `triggerAt` is the stem position of the trigger state. -/
structure LassoTrace (σ ι : Type) where
  machine : String
  property : String
  triggerAt : Nat
  stem : List (TraceEntry σ ι)
  cycle : List (TraceEntry σ ι)
  deriving Repr, BEq, Leanto.EncodeJson, Leanto.DecodeJson

/-- Some input of the class is enabled in `s`. -/
def classEnabled (c : FairAction ι) (s : σ) : Bool :=
  m.inputs.any fun i => c.member i && (m.step s i).isSome

/-- Run the entries' steps from `s`; the state reached if every entry is
an enabled step, on an input of the machine's `inputs` list, to the state
it names. -/
def replayEntries [BEq σ] [BEq ι] (s : σ) : List (TraceEntry σ ι) → Option σ
  | [] => some s
  | e :: es => match e.input with
    | none => none
    | some i =>
      if m.inputs.contains i && m.step s i == some e.state then replayEntries e.state es else none

/-- Independent check of a liveness counterexample: a real run from
`init`, the trigger holding at `triggerAt`, `goal` false from there on,
a closing cycle (or a stop), weakly fair for every class. -/
def checkLasso [BEq σ] [BEq ι] (l : Liveness σ) (t : LassoTrace σ ι) : Bool :=
  match t.stem with
  | [] => false
  | e0 :: rest =>
    let last := (e0 :: rest).getLast?.map (·.state)
    e0.state == m.init && e0.input.isNone &&
    (m.replayEntries e0.state rest).isSome &&
    (match t.stem[t.triggerAt]? with
     | none => false
     | some e => match l.trigger with
       | none => t.triggerAt == 0
       | some f => f e.state) &&
    (t.stem.drop t.triggerAt).all (fun e => !l.goal e.state) &&
    (match last with
     | none => false
     | some tl =>
       (m.replayEntries tl t.cycle == some tl) &&
       t.cycle.all (fun e => !l.goal e.state) &&
       (!t.cycle.isEmpty || m.inputs.all fun i => (m.step tl i).isNone) &&
       (m.fair.all fun c =>
         (tl :: t.cycle.map (·.state)).any (fun s => !m.classEnabled c s) ||
         t.cycle.any (fun e => e.input.any c.member)) &&
       (m.strong.all fun c =>
         (tl :: t.cycle.map (·.state)).all (fun s => !m.classEnabled c s) ||
         t.cycle.any (fun e => e.input.any c.member)))

/-- What a node of the certificate's rank tree is (see `LiveCert`). -/
inductive CertKind where
  /-- A component with no edge inside it: a run leaves it at once. -/
  | trivial
  /-- Weak class `c` (an index into `fair`) is enabled at every state of
  the node and taken by no edge inside it. -/
  | wf (c : Nat)
  /-- Strong class `c` (an index into `strong`) is taken by no edge inside
  the node; the states enabling it are cut off and the rest is ranked
  further down. -/
  | sf (c : Nat)
  deriving BEq, Hashable, Repr

/-- A certificate that a liveness property holds under the machine's
fairness (`Machine.checkLiveCert`): the states `rank`ed, each with a rank
vector (its path in a tree of strongly connected components: one Nat per
level, an edge going to a lower index at the level where the two paths
part), and per tree node (a vector prefix) its `kind`. -/
structure LiveCert (σ : Type) where
  rank : List (σ × List Nat)
  kinds : List (List Nat × CertKind)

/-- The search graph of a completed search, for the liveness analysis:
node `k` is the `k`-th visited state; `adj[k]` lists its edges (target node,
index in `inputs`); `mem[c][j]` says whether input `j` is in fairness class
`c`. Classes `0 … nw - 1` are the machine's weak classes (`fair`), the rest
its strong ones (`strong`). -/
structure LiveGraph where
  n : Nat
  adj : Array (Array (Nat × Nat))
  mem : Array (Array Bool)
  nw : Nat

/-- The graph of the search `r` of `m`. -/
def liveGraph [BEq σ] [Hashable σ] (r : Result σ ι) : LiveGraph := Id.run do
  have : Inhabited σ := ⟨m.init⟩
  let states := r.visitedList.toArray
  let mut idx : Std.HashMap σ Nat := {}
  for k in [0:states.size] do idx := idx.insert states[k]! k
  let mut adj : Array (Array (Nat × Nat)) := #[]
  for s in states do
    let mut es : Array (Nat × Nat) := #[]
    for (i, j) in m.inputs.zipIdx do
      if let some s' := m.step s i then es := es.push (idx[s']!, j)
    adj := adj.push es
  let mem := (m.fair ++ m.strong).toArray.map fun c => (m.inputs.map c.member).toArray
  return { n := states.size, adj, mem, nw := m.fair.length }

/-- Some edge of node `k` is in class `c`: the class is enabled at `k`
(the same as `classEnabled`, on the graph). -/
def LiveGraph.enabled (g : LiveGraph) (c k : Nat) : Bool :=
  (g.adj[k]!).any fun (_, j) => (g.mem[c]!)[j]!

/-- The arrays of `LiveGraph.sccs`, one slot per node of the graph: made once
for a whole decomposition and handed from call to call, so that a call costs
its own nodes and edges, not the graph's. `item[k]` is the last call node `k`
was in. -/
structure SccState where
  item : Array Nat
  index : Array Nat
  low : Array Nat
  onStack : Array Bool
  ptr : Array Nat
  comp : Array Nat

def SccState.new (n : Nat) : SccState where
  item := Array.replicate n 0
  index := Array.replicate n n
  low := Array.replicate n 0
  onStack := Array.replicate n false
  ptr := Array.replicate n 0
  comp := Array.replicate n n

/-- Strongly connected components of the subgraph on `nodes` (ascending;
iterative Tarjan), as call number `it` (above every earlier one, and above
0). In the state returned, `item[k] == it` says that `k` is one of `nodes`,
and `comp[k]` is then its component's number; with it, the number of
components. A component's number is above those of every component it has an
edge to. -/
def LiveGraph.sccs (g : LiveGraph) (it : Nat) (nodes : Array Nat) (st : SccState) :
    SccState × Nat := Id.run do
  let n := g.n
  let adj := g.adj
  let ⟨item, index, low, onStack, ptr, comp⟩ := st
  let mut item := item
  let mut index := index
  let mut low := low
  let mut onStack := onStack
  let mut ptr := ptr
  let mut comp := comp
  for k in nodes do
    item := item.set! k it; index := index.set! k n; ptr := ptr.set! k 0
  let mut counter := 0
  let mut ncomp := 0
  let mut stack : Array Nat := #[]
  for root in nodes do
    if index[root]! != n then continue
    index := index.set! root counter; low := low.set! root counter; counter := counter + 1
    stack := stack.push root; onStack := onStack.set! root true
    let mut calls : Array Nat := #[root]
    while !calls.isEmpty do
      let v := calls.back!
      if ptr[v]! < (adj[v]!).size then
        let (w, _) := (adj[v]!)[ptr[v]!]!
        ptr := ptr.modify v (· + 1)
        if item[w]! != it then continue
        if index[w]! == n then
          index := index.set! w counter; low := low.set! w counter; counter := counter + 1
          stack := stack.push w; onStack := onStack.set! w true
          calls := calls.push w
        else if onStack[w]! then
          low := low.set! v (min low[v]! index[w]!)
      else
        calls := calls.pop
        if low[v]! == index[v]! then
          let mut going := true
          while going do
            let w := stack.back!
            stack := stack.pop
            onStack := onStack.set! w false
            comp := comp.set! w ncomp
            if w == v then going := false
          ncomp := ncomp + 1
        if !calls.isEmpty then
          let p := calls.back!
          low := low.set! p (min low[p]! low[v]!)
  return ({ item, index, low, onStack, ptr, comp }, ncomp)

/-- What the fairness-aware decomposition of the `¬goal` region found.
`fcomp[k]` numbers the *fair* strongly connected sub-components (see
`LiveGraph.decompose`), `n` for a node in none. Every other region node has
a rank vector `vec[k]` (its path in the decomposition tree), and `kinds`
says what each tree node is: the certificate's data. -/
structure Decomp where
  nfair : Nat
  fcomp : Array Nat
  vec : Array (List Nat)
  kinds : Array (List Nat × CertKind)

/-- Emerson–Lei decomposition of the subgraph on `region`. Work list of
(tree node, active nodes). The strongly connected components of the active
nodes are the children, numbered as `sccs` numbers them (an edge between two
children goes to the lower one). For a component `C`:
* no edge inside `C`: `trivial`;
* a weak class enabled at every state of `C`, taken by no edge inside `C`:
  `wf c` (no sub-run of `C` is weakly fair either: nothing to refine);
* a strong class enabled somewhere in `C`, taken by no edge inside `C`:
  `sf c`. A strongly fair run staying in `C` visits the states enabling `c`
  only finitely often, so those states are cut off (they keep the rank
  vector of `C`) and the rest of `C` is decomposed in turn;
* otherwise `C` is *fair*: a closed walk through all of it is fair.
Each cut removes the states enabling a class, so a class is cut at most
once on a path and the tree has depth at most `strong.length + 1`; the nodes
listed in the whole work list are at most that many times the region's. With no
strong class nothing is cut: the fair components are the old weak-fairness
ones. -/
def LiveGraph.decompose (g : LiveGraph) (region : Array Bool) : Decomp := Id.run do
  let n := g.n
  let nc := g.mem.size
  let mut fcomp : Array Nat := Array.replicate n n
  let mut nfair := 0
  let mut vec : Array (List Nat) := Array.replicate n []
  let mut kinds : Array (List Nat × CertKind) := #[]
  let mut work : Array (List Nat × Array Nat) := #[([], (Array.range n).filter (region[·]!))]
  let mut wi := 0
  let mut st := SccState.new n
  while wi < work.size do
    let (p, nodes) := work[wi]!
    wi := wi + 1
    let (st', ncomp) := g.sccs wi nodes st
    st := st'
    let mut members : Array (Array Nat) := Array.replicate ncomp #[]
    for k in nodes do members := members.modify st.comp[k]! (·.push k)
    for ci in [0:ncomp] do
      let cs := members[ci]!
      let q := p ++ [ci]
      let mut hasEdge := false
      let mut taken : Array Bool := Array.replicate nc false
      for k in cs do
        for (w, j) in g.adj[k]! do
          if st.item[w]! == wi && st.comp[w]! == ci then
            hasEdge := true
            for c in [0:nc] do
              if (g.mem[c]!)[j]! then taken := taken.set! c true
      let mut verdict : Option CertKind := none
      if !hasEdge then verdict := some .trivial
      else
        for c in [0:g.nw] do
          if verdict.isNone && !taken[c]! && cs.all (g.enabled c ·) then verdict := some (.wf c)
        for c in [g.nw:nc] do
          if verdict.isNone && !taken[c]! && cs.any (g.enabled c ·) then verdict := some (.sf (c - g.nw))
      match verdict with
      | none =>
        for k in cs do fcomp := fcomp.set! k nfair
        nfair := nfair + 1
      | some .trivial =>
        kinds := kinds.push (q, .trivial)
        for k in cs do vec := vec.set! k q
      | some (.wf c) =>
        kinds := kinds.push (q, .wf c)
        for k in cs do vec := vec.set! k q
      | some (.sf c) =>
        kinds := kinds.push (q, .sf c)
        let mut sub : Array Nat := #[]
        for k in cs do
          if g.enabled (g.nw + c) k then vec := vec.set! k q
          else sub := sub.push k
        if !sub.isEmpty then work := work.push (q, sub)
  return { nfair, fcomp, vec, kinds }

/-- A fair run violating `l`, as a lasso, if there is one (`none`: `l`
holds of the bounded model under the machine's fairness). `r` is the
completed search of `m`. With `realOnly`, only targets whose cycle need
not lie wholly in `atBound` states count: fair components with a
non-`atBound` member and non-`atBound` stops. A component that is not
wholly at the bound does contain a fair closed walk through one of its
non-bound states (strong connectivity: visit it, then the fairness
witnesses as usual), and the walk built below does visit one, so
`realOnly` misses no non-bound lasso — in particular the search never
stops at an at-bound lasso and overlooks a real one. Without
`realOnly` every fair target counts, as before. -/
def liveLassoMode [BEq σ] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (name : String) (r : Result σ ι) (l : Liveness σ) (realOnly : Bool) :
    Option (LassoTrace σ ι) := Id.run do
  have : Inhabited σ := ⟨m.init⟩
  let states := r.visitedList.toArray
  let g := m.liveGraph r
  let n := g.n
  let nc := g.mem.size
  let adj := g.adj
  let mem := g.mem
  let region : Array Bool := states.map fun s => !l.goal s
  let enabled := fun (c k : Nat) => g.enabled c k
  -- the fair strongly connected (sub-)components of the `¬goal` states
  let d := g.decompose region
  let fcomp := d.fcomp
  let boundState : Array Bool := states.map m.atBound
  let mut compNonBound : Array Bool := Array.replicate d.nfair false
  for k in [0:n] do
    if region[k]! && fcomp[k]! != n && !boundState[k]! then
      compNonBound := compNonBound.set! (fcomp[k]!) true
  -- targets: states from which a fair run can stay in `¬goal` forever;
  -- with `realOnly`, only those that can do so off the bound
  let target : Array Bool := (List.range n).toArray.map fun k =>
    region[k]! && (if realOnly then
      ((adj[k]!).isEmpty && !boundState[k]!) ||
        (fcomp[k]! != n && compNonBound[fcomp[k]!]!)
    else (adj[k]!).isEmpty || fcomp[k]! != n)
  let mut radj : Array (Array (Nat × Nat)) := Array.replicate n #[]
  for k in [0:n] do
    if !region[k]! then continue
    for (w, j) in adj[k]! do
      if region[w]! then radj := radj.modify w (·.push (k, j))
  let mut reach := target
  let mut nxt : Array (Option (Nat × Nat)) := Array.replicate n none
  let mut queue : Array Nat := (List.range n).toArray.filter (target[·]!)
  let mut qi := 0
  while qi < queue.size do
    let w := queue[qi]!
    qi := qi + 1
    for (v, j) in radj[w]! do
      if !reach[v]! then
        reach := reach.set! v true
        nxt := nxt.set! v (some (w, j))
        queue := queue.push v
  -- the first (breadth-first) reachable trigger state that can be trapped
  let some p := (List.range n).find? (fun k =>
      region[k]! && reach[k]! &&
      match l.trigger with
      | none => k == 0
      | some f => f states[k]!) | return none
  -- from the trigger state to a target
  let mut walk : Array (Nat × Nat) := #[]
  let mut cur := p
  while !target[cur]! do
    let some (w, j) := nxt[cur]! | break
    walk := walk.push (w, j)
    cur := w
  let t := cur
  -- the cycle: a closed walk from `t` meeting every class's witness
  let mut cyc : Array (Nat × Nat) := #[]
  if !(adj[t]!).isEmpty then
    let ct := fcomp[t]!
    let members := (List.range n).toArray.filter fun v => region[v]! && fcomp[v]! == ct
    let pathIn := fun (a b : Nat) => Id.run do
      let mut prev : Std.HashMap Nat (Nat × Nat) := {}
      let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert a
      let mut q : Array Nat := #[a]
      let mut qi := 0
      while qi < q.size && !seen.contains b do
        let v := q[qi]!
        qi := qi + 1
        for (w, j) in adj[v]! do
          if region[w]! && fcomp[w]! == ct && !seen.contains w then
            seen := seen.insert w
            prev := prev.insert w (v, j)
            q := q.push w
      let mut out : List (Nat × Nat) := []
      let mut c := b
      while c != a do
        let some (v, j) := prev[c]? | break
        out := (c, j) :: out
        c := v
      return out.toArray
    let internal := fun (c : Nat) => members.findSome? fun u =>
      (adj[u]!).findSome? fun (w, j) =>
        if region[w]! && fcomp[w]! == ct && (mem[c]!)[j]! then some (u, w, j) else none
    let anyEdge := members.findSome? fun u =>
      (adj[u]!).findSome? fun (w, j) =>
        if region[w]! && fcomp[w]! == ct then some (u, w, j) else none
    let mut pos := t
    if realOnly && boundState[t]! then
      if let some v := members.find? (fun v => !boundState[v]!) then
        cyc := cyc ++ pathIn pos v; pos := v
    for c in [0:nc] do
      if c < g.nw then
        -- weak: a state where the class is disabled, else an edge taking it
        match members.find? (!enabled c ·) with
        | some d => cyc := cyc ++ pathIn pos d; pos := d
        | none =>
          if let some (u, w, j) := internal c then
            cyc := cyc ++ pathIn pos u; cyc := cyc.push (w, j); pos := w
      else if members.any (enabled c ·) then
        -- strong: enabled somewhere in the component, so an edge taking it
        if let some (u, w, j) := internal c then
          cyc := cyc ++ pathIn pos u; cyc := cyc.push (w, j); pos := w
    if cyc.isEmpty then
      if let some (u, w, j) := anyEdge then
        cyc := cyc ++ pathIn pos u; cyc := cyc.push (w, j); pos := w
    cyc := cyc ++ pathIn pos t
  let entry := fun (w j : Nat) => ({ state := states[w]!, input := m.inputs[j]? } : TraceEntry σ ι)
  let head := (m.traceTo name r states[p]!).steps
  let lasso : LassoTrace σ ι :=
    { machine := name, property := l.name, triggerAt := head.length - 1,
      stem := head ++ walk.toList.map (fun (w, j) => entry w j),
      cycle := cyc.toList.map fun (w, j) => entry w j }
  return some lasso

/-- A fair run violating `l`, as a lasso, if there is one (`none`: `l`
holds of the bounded model under the machine's fairness), counting
at-bound lassos too. `r` is the completed search of `m`. -/
def liveLasso [BEq σ] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (name : String) (r : Result σ ι) (l : Liveness σ) : Option (LassoTrace σ ι) :=
  m.liveLassoMode name r l false

/-- A fair run violating `l` whose cycle is not wholly in `atBound`
states, if there is one. -/
def liveLassoReal [BEq σ] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (name : String) (r : Result σ ι) (l : Liveness σ) : Option (LassoTrace σ ι) :=
  m.liveLassoMode name r l true

/-- Whether a lasso's cycle lies wholly in `atBound` states: the state
the cycle starts from (the last stem state) and every cycle state. For
an empty cycle (a stop) that is just the stop state, where the run
stutters. -/
def lassoAtBound (t : LassoTrace σ ι) : Bool :=
  match t.stem.getLast? with
  | none => false
  | some e => (e.state :: t.cycle.map (·.state)).all m.atBound

/-- The human-readable lasso: the stem steps, then the cycle steps,
marking where the loop starts (the last stem state). An empty cycle
is a stop there; otherwise the last cycle step is back at that state. -/
def humanLassoText [EncodeJson σ] [EncodeJson ι] (t : LassoTrace σ ι) : String :=
  if t.stem.isEmpty then ""
  else humanStepsText (t.stem ++ t.cycle) (some (t.stem.length - 1))
    (some (if t.cycle.isEmpty then "the machine stops here (no input is enabled)"
          else "back at the loop start; this cycle repeats forever"))

/-- The fairness assumed, for messages. -/
def fairText : String :=
  if m.fair.isEmpty && m.strong.isEmpty then
    "no fairness beyond the implicit weak fairness of the whole machine (a run stutters only at a stop, where no input is enabled)"
  else " and ".intercalate
    ((if m.fair.isEmpty then [] else ["weak fairness of " ++ ", ".intercalate (m.fair.map (·.name))]) ++
     (if m.strong.isEmpty then [] else ["strong fairness of " ++ ", ".intercalate (m.strong.map (·.name))]))


end Machine

end Leanto
