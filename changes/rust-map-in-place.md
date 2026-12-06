---
section: Fixed
---
- Rust: `m.insert k ((m.getD k d).push x)` copied the whole map on every
  call (the map was cloned before the argument that reads it ran), and
  `m.alter`/`m.modify` copied the value they update (an array inside a map
  never updated in place): both were O(n) per call where Lean is O(1).
  Arguments that read a method's receiver are now evaluated first (a
  `let`), so the map moves; `alter`/`modify` take the value out of a map
  nothing else holds and pass it to the function. New benchmarks
  `perf.mapGetDInsert`, `perf.mapAlterPush`, `perf.mapModifyPush`
  (Fixtures/MapUpdate.lean; samples/Rust friction 4, 5).
