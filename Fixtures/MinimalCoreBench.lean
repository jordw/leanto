import Leanto
import Examples.Raft

/-! Benchmarks of the minimal-core trial (docs/spikes/minimal-core): each
does about 100,000 element visits of `List.filter`, `List.find?` or
`List.any` on a list of `n` elements (`max 1 (100000 / n)` calls), so the
time per call at `n` = 10, 1,000 and 100,000 shows the per-call and the
per-element cost. Every function captures the repetition counter, as most
real lambdas capture something. Timed by the `perf.mc*` benchmarks
(Fixtures.Perf.runPerf, docs/spikes/minimal-core/benches.tsv). -/

namespace Fixtures.MinimalCoreBench

/-- `filter` keeps two thirds of the list. (The repetitions are a `foldl`,
the same in both forms: a recursive helper whose lambda captured its
counter would not become a loop in the primitive form.) -/
def filterReps (xs : List Nat) (reps : Nat) : Nat :=
  (List.range reps).foldl (fun acc k => acc + (xs.filter (fun x => x % 3 != k % 3)).length) 0

/-- `find?` of the last element: a full scan. -/
def findReps (xs : List Nat) (last reps : Nat) : Nat :=
  (List.range reps).foldl (fun acc k => acc + ((xs.find? (fun x => x + k % 1 == last)).getD 0)) 0

/-- `any` with no match: a full scan. -/
def anyReps (xs : List Nat) (n reps : Nat) : Nat :=
  (List.range reps).foldl (fun acc k => acc + if xs.any (fun x => x > n + k) then 1 else 0) 0

/-- An app: `Examples.Raft`'s simulated cluster of 5 nodes, `n` scheduler
steps, then its log-matching check (`find?` per client request, `filter`
in `Cluster.init` and per pair of nodes in `logMatching`). -/
def raft (n : Nat) : Nat :=
  let cfg : Examples.Raft.Config :=
    { size := 5, timeoutPct := 3, heartbeatPct := 8, clientPct := 5, crashPct := 1,
      partitionPct := 1, dropPct := 10, dupPct := 5 }
  let c := Examples.Raft.simulate cfg 4242 n
  c.requests + c.leaders.length + (if c.logMatching then 1 else 0)

@[leanto] def check (w : String) (n : Nat) : Nat :=
  let xs := List.range n
  let reps := max 1 (100000 / max n 1)
  match w with
  | "mcFilter" => filterReps xs reps
  | "mcFind" => findReps xs (n - 1) reps
  | "mcAny" => anyReps xs n reps
  | "mcRaft" => raft n
  | _ => 0

end Fixtures.MinimalCoreBench
