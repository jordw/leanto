import Leanto.Machine.Liveness

/-!
`LiveGraph.decompose` against `refDecompose`, the plain way to write it (an
array over every node of the graph for each part it refines, all kept to the
end): the same answer on random graphs, and memory that follows the graph,
not the number of parts. Run by `tests/machine/decompose.sh`.
-/

open Leanto Leanto.Machine

def refSccs (g : LiveGraph) (act : Array Bool) : Array Nat × Nat := Id.run do
  let n := g.n
  let adj := g.adj
  let mut index : Array Nat := Array.replicate n n
  let mut low : Array Nat := Array.replicate n 0
  let mut onStack : Array Bool := Array.replicate n false
  let mut comp : Array Nat := Array.replicate n n
  let mut ptr : Array Nat := Array.replicate n 0
  let mut counter := 0
  let mut ncomp := 0
  let mut stack : Array Nat := #[]
  for root in [0:n] do
    if !act[root]! || index[root]! != n then continue
    index := index.set! root counter; low := low.set! root counter; counter := counter + 1
    stack := stack.push root; onStack := onStack.set! root true
    let mut calls : Array Nat := #[root]
    while !calls.isEmpty do
      let v := calls.back!
      if ptr[v]! < (adj[v]!).size then
        let (w, _) := (adj[v]!)[ptr[v]!]!
        ptr := ptr.modify v (· + 1)
        if !act[w]! then continue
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
  return (comp, ncomp)

def refDecompose (g : LiveGraph) (region : Array Bool) : Decomp := Id.run do
  let n := g.n
  let nc := g.mem.size
  let mut fcomp : Array Nat := Array.replicate n n
  let mut nfair := 0
  let mut vec : Array (List Nat) := Array.replicate n []
  let mut kinds : Array (List Nat × CertKind) := #[]
  let mut work : Array (List Nat × Array Bool) := #[([], region)]
  let mut wi := 0
  while wi < work.size do
    let (p, act) := work[wi]!
    wi := wi + 1
    let (comp, ncomp) := refSccs g act
    let mut members : Array (Array Nat) := Array.replicate ncomp #[]
    for k in [0:n] do
      if act[k]! then members := members.modify comp[k]! (·.push k)
    for ci in [0:ncomp] do
      let cs := members[ci]!
      let q := p ++ [ci]
      let mut hasEdge := false
      let mut taken : Array Bool := Array.replicate nc false
      for k in cs do
        for (w, j) in g.adj[k]! do
          if act[w]! && comp[w]! == ci then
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
        let mut sub : Array Bool := Array.replicate n false
        for k in cs do
          if g.enabled (g.nw + c) k then vec := vec.set! k q
          else sub := sub.set! k true
        if cs.any (!g.enabled (g.nw + c) ·) then work := work.push (q, sub)
  return { nfair, fcomp, vec, kinds }


def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A random graph: up to 12 nodes and 4 inputs, up to 2 weak and 3 strong classes; and a random region. -/
def random (seed : UInt64) : LiveGraph × Array Bool := Id.run do
  let mut s := next (next seed)
  let mut draw : Array Nat := #[]
  for _ in [0:160] do
    s := next s
    draw := draw.push (s >>> 33).toNat
  let n := 1 + draw[0]! % 12
  let ni := 1 + draw[1]! % 4
  let nw := draw[2]! % 3
  let nc := nw + draw[3]! % 4
  let mut at_ := 4
  let mut adj : Array (Array (Nat × Nat)) := #[]
  for _ in [0:n] do
    let mut es : Array (Nat × Nat) := #[]
    for j in [0:ni] do
      let d := draw[at_]!
      at_ := at_ + 1
      if d % 5 < 3 then es := es.push ((d / 5) % n, j)
    adj := adj.push es
  let mut mem : Array (Array Bool) := #[]
  for _ in [0:nc] do
    let mut row : Array Bool := #[]
    for _ in [0:ni] do
      row := row.push (draw[at_]! % 3 == 0)
      at_ := at_ + 1
    mem := mem.push row
  let mut region : Array Bool := #[]
  for _ in [0:n] do
    region := region.push (draw[at_]! % 8 != 0)
    at_ := at_ + 1
  return ({ n, adj, mem, nw }, region)

def said (d : Decomp) : String :=
  let kind : CertKind → String
    | .trivial => "t" | .wf c => s!"w{c}" | .sf c => s!"s{c}"
  s!"{d.nfair} {d.fcomp} {d.vec} {d.kinds.map fun (p, k) => (p, kind k)}"

/-- `m` three-node cycles in a row, each but the last (a fair part: nothing leaves it) cut by the
strong class at one node: `m - 1` parts to refine. -/
def manyParts (m : Nat) : LiveGraph where
  n := 3 * m
  adj := (Array.range (3 * m)).map fun k =>
    let next := (if k % 3 == 2 then k - 2 else k + 1, 0)
    if k % 3 == 0 && k + 3 < 3 * m then #[next, (k + 3, 1)] else #[next]
  mem := #[#[false, true]]
  nw := 0

def peakKb : IO Nat := do
  for l in (← IO.FS.lines "/proc/self/status") do
    if l.startsWith "VmHWM:" then return (l.toList.filter Char.isDigit |> String.ofList).toNat!
  throw (IO.userError "no VmHWM in /proc/self/status")

#eval show IO Unit from do
  let mut refined := 0
  let mut fair := 0
  for seed in [0:20000] do
    let (g, region) := random seed.toUInt64
    let got := g.decompose region
    unless said got == said (refDecompose g region) do
      throw (IO.userError s!"graph {seed}: {said got}, want {said (refDecompose g region)}")
    if got.vec.any (·.length > 1) then refined := refined + 1
    if got.nfair > 0 then fair := fair + 1
  unless refined > 200 && fair > 200 do
    throw (IO.userError s!"the random graphs say little: {refined} refined, {fair} with a fair part")
  IO.println s!"same on 20000 graphs ({refined} refined, {fair} with a fair part)"
  let small := manyParts 50
  let all := Array.replicate small.n true
  unless said (small.decompose all) == said (refDecompose small all) do
    throw (IO.userError "50 cycles in a row: not the plain answer")
  let g := manyParts 4000
  let before ← peakKb
  let d := g.decompose (Array.replicate g.n true)
  unless d.nfair == 1 && (d.vec.filter (·.isEmpty)).size == 3 do
    throw (IO.userError "the large graph: only the last cycle is fair")
  let grew := (← peakKb) - before
  -- An array over the graph kept for each part would be 380 MB.
  unless grew < 100000 do throw (IO.userError s!"12000 nodes in 4000 parts took {grew} kB")
  IO.println "12000 nodes in 4000 parts: memory follows the graph"
