import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import Leanto.Json
import Leanto.JsonDecode
import Leanto.Workflow
import Leanto.Machine.Chunks
import Leanto.Machine.LiveCertificates

namespace Leanto

namespace Machine

variable {σ ι : Type} (m : Machine σ ι)

/-! ## Parallel search and certificate re-checks

The sequential definitions above (`bfs`, `checkCertificateFast`,
`checkSettleCertificateFast`, `checkLiveCertFast`) are the ones the
soundness theorems are stated about, and stay untouched. Below are the
chunked versions `leanto check` actually runs: the search is expanded one
frontier level at a time, workers computing each state's successors from
the level's read-only visited snapshot (shared, never copied), and the
merge walks chunks, states and inputs in the sequential order, so
discovery order, parents, counts and the first violation are the
sequential ones. The re-checks split the visited list into contiguous
chunks (`parChunksFor`), evaluate chunk-local predicates in parallel
over shared read-only hash sets/maps, and AND (or first-match) the chunk
verdicts in order; the `*Chunked_eq` theorems prove the chunked verdict
equals the sequential one. `LEANTO_THREADS≤1` (or a tiny input) runs the
sequential definitions themselves. -/

/-- One state's obligations in `checkCertificateFast`, against the visited
hash set: invariants hold, and every step lands in the set. -/
def certStateOkFast [BEq σ] [Hashable σ] (set : Std.HashSet σ) (s : σ) : Bool :=
  m.invariantsHold s && m.inputs.all fun i => (m.step s i).all (set.contains ·)

/-- The chunked certificate check over an explicit chunking of `visited`. -/
def checkCertificateFastChunked [BEq σ] [Hashable σ] (visited : List σ)
    (css : List (List σ)) : Bool :=
  let set := Std.HashSet.ofList visited
  set.contains m.init && css.all (fun c => c.all (m.certStateOkFast set))

theorem checkCertificateFastChunked_eq [BEq σ] [Hashable σ] [EquivBEq σ] [LawfulHashable σ]
    (visited : List σ) (css : List (List σ)) (hcss : css.flatten = visited) :
    m.checkCertificateFastChunked visited css = m.checkCertificateFast visited := by
  show ((Std.HashSet.ofList visited).contains m.init &&
      css.all (fun c => c.all fun s => m.invariantsHold s &&
        m.inputs.all fun i => (m.step s i).all (fun x => (Std.HashSet.ofList visited).contains x))) =
    ((Std.HashSet.ofList visited).contains m.init && visited.all m.invariantsHold &&
      visited.all fun s => m.inputs.all fun i =>
        (m.step s i).all (fun x => (Std.HashSet.ofList visited).contains x))
  rw [← par_all_flatten, hcss, par_all_and, Bool.and_assoc]

/-- `checkCertificateFast` over parallel chunks (one shared visited hash
set, built once and read by every worker). -/
def checkCertificateFastPar [BEq σ] [Hashable σ] (visited : List σ) : Bool :=
  if parWorkers ≤ 1 then m.checkCertificateFast visited
  else
    let set := Std.HashSet.ofList visited
    set.contains m.init && parAllTasks (m.certStateOkFast set) (parChunksFor visited)

/-- The chunked settle-certificate check over an explicit chunking. -/
def checkSettleCertificateFastChunked [BEq σ] [Hashable σ] (_visited : List σ)
    (dist : List (σ × Nat)) (css : List (List σ)) : Bool :=
  css.all (fun c => c.all (m.settleStepOkFast (distMapOf dist)))

theorem checkSettleCertificateFastChunked_eq [BEq σ] [Hashable σ] [EquivBEq σ] [LawfulHashable σ]
    (visited : List σ) (dist : List (σ × Nat)) (css : List (List σ))
    (hcss : css.flatten = visited) :
    m.checkSettleCertificateFastChunked visited dist css =
      m.checkSettleCertificateFast visited dist := by
  unfold checkSettleCertificateFastChunked checkSettleCertificateFast
  rw [← par_all_flatten, hcss]

/-- `checkSettleCertificateFast` over parallel chunks (one shared distance
map, built once and read by every worker). -/
def checkSettleCertificateFastPar [BEq σ] [Hashable σ] (visited : List σ)
    (dist : List (σ × Nat)) : Bool :=
  if parWorkers ≤ 1 then m.checkSettleCertificateFast visited dist
  else parAllTasks (m.settleStepOkFast (distMapOf dist)) (parChunksFor visited)

/-- The settle ranking, computed level by level in parallel: settled
states at distance `0`, then rounds assigning each still-unranked state
one more than the smallest distance of a successor that is already
ranked (workers read the round's ranked map snapshot, shared). The set
of ranked states and the certificate's validity are the sequential
`settleDistances`'s (both rank exactly the states that can reach a
settled state, and every ranked state steps to a strictly smaller
distance); the distances are the shortest ones, where the sequential
pass order can assign larger ones. Only the map built from the result
is ever consumed, and it is validated by
`checkSettleCertificateFastPar` before use. -/
def settleDistancesPar [BEq σ] [Hashable σ] (visited : List σ) : List (σ × Nat) := Id.run do
  if parWorkers ≤ 1 then return m.settleDistances visited
  have : Inhabited σ := ⟨m.init⟩
  let mut ranked : Std.HashMap σ Nat := {}
  let mut dist : List (σ × Nat) := []
  for s in visited do
    if m.settled s then
      dist := (s, 0) :: dist
      ranked := ranked.insert s 0
  let mut unranked := visited.filter fun s => (ranked[s]?).isNone
  while !unranked.isEmpty do
    let snap := ranked
    let worker : List σ → List (σ × Option Nat) := fun chunk =>
      chunk.map fun s =>
        (s, m.inputs.foldl (fun acc i => match m.step s i with
          | none => acc
          | some s' =>
            match snap[s']? with
            | none => acc
            | some d => some ((acc.getD (d + 1)).min (d + 1))) none)
    let results := parMapTasks worker (parChunksFor unranked)
    let mut changed := false
    let mut nextUnranked : Array σ := #[]
    for chunkRes in results do
      for (s, best) in chunkRes do
        match best with
        | none => nextUnranked := nextUnranked.push s
        | some d =>
          ranked := ranked.insert s d
          dist := (s, d) :: dist
          changed := true
    unranked := nextUnranked.toList
    if !changed then break
  return dist

/-- Breadth-first search, expanded one frontier level at a time with the
level's states split into parallel chunks. Workers read the level's
visited snapshot (shared, never copied) and emit each state's successors
that are neither already visited nor seen earlier in the worker's chunk,
with the first failing invariant's name if the successor breaks one.
The merge then walks chunks, states and inputs in the sequential order
and inserts, parents and counts exactly as `bfs` does — including
stopping the transition count at (and including) the pair that first
discovers a bad state — so `visitedList`, `parent`, `transitions` and
`failure` are `bfs`'s, byte for byte. -/
def bfsPar [BEq σ] [Hashable σ] : Result σ ι := Id.run do
  if parWorkers ≤ 1 then return m.bfs
  have : Inhabited σ := ⟨m.init⟩
  let badName : σ → Option String := fun s' =>
    if m.invariantsHold s' then none
    else some ((m.invariants.find? (!·.holds s')).map (·.name) |>.getD "?")
  let mut visited : Std.HashSet σ := {}
  let mut order : Array σ := #[]
  let mut parent : Std.HashMap σ (σ × ι) := {}
  let mut transitions := 0
  let mut failure : Option (String × σ) := none
  visited := visited.insert m.init
  order := order.push m.init
  if !m.invariantsHold m.init then
    failure := some ((badName m.init).getD "?", m.init)
  let mut frontier : List σ := [m.init]
  while !frontier.isEmpty && failure.isNone do
    let snapshot := visited
    let worker : List σ → List (σ × List (Nat × ι × σ × Option String)) := fun chunk => Id.run do
      let mut seen : Std.HashSet σ := {}
      let mut out : List (σ × List (Nat × ι × σ × Option String)) := []
      for s in chunk do
        let mut cands : List (Nat × ι × σ × Option String) := []
        for (i, idx) in m.inputs.zipIdx do
          let some s' := m.step s i | continue
          if snapshot.contains s' || seen.contains s' then continue
          seen := seen.insert s'
          cands := (idx, i, s', badName s') :: cands
        out := (s, cands.reverse) :: out
      return out.reverse
    let results := parMapTasks worker (parChunksFor frontier)
    let mut nextArr : Array σ := #[]
    let mut offset := 0
    let mut stop := false
    for chunkRes in results do
      if stop then break
      for (s, cands) in chunkRes do
        if stop then break
        for (idx, i, s', bad) in cands do
          if visited.contains s' then continue
          visited := visited.insert s'
          order := order.push s'
          parent := parent.insert s' (s, i)
          nextArr := nextArr.push s'
          if let some invName := bad then
            transitions := transitions + (offset * m.inputs.length + idx + 1)
            failure := some (invName, s')
            stop := true
            break
        offset := offset + 1
    if failure.isNone then
      transitions := transitions + frontier.length * m.inputs.length
    frontier := nextArr.toList
  return { visited, visitedList := order.toList, transitions, failure, parent }



end Machine

end Leanto
