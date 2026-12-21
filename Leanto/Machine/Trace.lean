import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import Leanto.Json
import Leanto.JsonDecode
import Leanto.Workflow
import Leanto.Machine.Chunks
import Leanto.Machine.Symmetry

namespace Leanto

namespace Machine

variable {σ ι : Type} (m : Machine σ ι)

/-- The shortest input sequence reaching `target` (rebuilt from the
search's parent map), with the states along it, `init` first. -/
def pathTo [BEq σ] [Hashable σ] (r : Result σ ι) (target : σ) : List ι × List σ := Id.run do
  let mut inputs : List ι := []
  let mut states : List σ := [target]
  let mut cur := target
  while cur != m.init do
    match r.parent[cur]? with
    | some (p, i) => inputs := i :: inputs; states := p :: states; cur := p
    | none => break
  return (inputs, states)

/-- The trace to `target`, in the replay shape. -/
def traceTo [BEq σ] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (name : String) (r : Result σ ι) (target : σ) : Trace σ ι :=
  let (inputs, states) := m.pathTo r target
  { machine := name,
    steps := states.zipIdx.map fun (s, k) =>
      { state := s, input := if k == 0 then none else inputs[k - 1]? } }

/-- The trace to `target` as JSON text. -/
def traceText [BEq σ] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (name : String) (r : Result σ ι) (target : σ) : String :=
  encodeJson (m.traceTo name r target)

/-- Distances to a settled state, by backward search from the settled
visited states over the bounded model's transitions. Passes repeat until
one ranks nothing new (more passes would repeat it); lookups go through a
hash map, the result is the list `checkSettleCertificate` reads. -/
def settleDistances [BEq σ] [Hashable σ] (visited : List σ) : List (σ × Nat) := Id.run do
  let mut dist : List (σ × Nat) := []
  let mut ranked : Std.HashMap σ Nat := {}
  for s in visited do
    if m.settled s then
      dist := (s, 0) :: dist
      ranked := ranked.insert s 0
  for _ in visited do
    let mut changed := false
    for s in visited do
      if ranked.contains s then continue
      for i in m.inputs do
        let some s' := m.step s i | continue
        if let some d := ranked[s']? then
          dist := (s, d + 1) :: dist
          ranked := ranked.insert s (d + 1)
          changed := true
          break
    if !changed then break
  return dist


end Machine

end Leanto
