import Std.Data.TreeMap

/-! Scaling benchmarks for `Std.TreeMap`: the `tmap_*` rows of docs/costs.md
(docs/design.md §3.3.1). `perf.tmap<Name>` (Fixtures/Perf.lean) times them in
Lean and in every language, and tests/perf/compare.py compares how the time
grows.

Each benchmark builds a map of `n` Nat keys and then does one pass of one
operation, so its time is the build's O(n log n) plus the pass's. The build
inserts the keys in increasing order (`tmapInsertSorted`, and the lookup,
erase and traversal passes), in decreasing order (`tmapInsertReverse`), or in
a pseudo-random order (`tmapInsertRandom`: `i * 2654435761 mod 2^32`, a
bijection, so the keys are distinct and not sorted). The insert benchmarks
measure only the build. `tmapGet` and `tmapContains` look up `2n` keys, half
of them absent; `tmapErase` erases all `n` keys in increasing order;
`tmapToList` and `tmapFold` make one pass over the entries. -/

namespace Fixtures.OrderedMapPerf

open Std

/-- The keys of the build, in the order its benchmark inserts them. -/
def keysOf : String → Nat → List Nat
  | "tmapInsertReverse", n => (List.range n).reverse
  | "tmapInsertRandom", n => (List.range n).map fun i => i * 2654435761 % 4294967296
  | _, n => List.range n

/-- A map from `n` keys (in the order of `keysOf w n`) to themselves. -/
def build (w : String) (n : Nat) : TreeMap Nat Nat :=
  (keysOf w n).foldl (fun m k => m.insert k k) ∅

/-- `perf.tmap<Name>` at `n`: a checksum of the operation's result. -/
def run (w : String) (n : Nat) : Nat :=
  match w with
  | "tmapInsertSorted" | "tmapInsertReverse" | "tmapInsertRandom" => (build w n).size
  | "tmapGet" =>
    let m := build w n
    (List.range (2 * n)).foldl (fun acc k => acc + m.getD k 0) 0
  | "tmapContains" =>
    let m := build w n
    (List.range (2 * n)).foldl (fun acc k => if m.contains k then acc + 1 else acc) 0
  | "tmapErase" =>
    let m := (List.range n).foldl (fun m k => m.erase k) (build w n)
    m.size
  | "tmapToList" => (build w n).toList.length
  | "tmapFold" => (build w n).foldl (fun acc k v => acc + k + v) 0
  | _ => 0

end Fixtures.OrderedMapPerf
