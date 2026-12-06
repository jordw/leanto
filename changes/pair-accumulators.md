---
section: Fixed
---
- TypeScript, Ruby, Python, Java, Go: a fold or loop whose accumulator is a
  pair holding arrays (`es.foldl (fun (s, out) e => …) (s, #[])`) copied an
  array on every push; it is now updated in place, as a structure's field
  is: a pair's components are places in the ownership analysis
  (Leanto/Own.lean). A closed lambda Lean hoists out of a loop
  (`fx.foldl (·.push ·) out`) is put back into the fold that uses it
  first, so it is analysed too. samples/Go's batch `run` over a pair went
  from a copy per push to in place (Fixtures/PairFold.lean,
  `perf.pairFold`; samples/Go F2). Functions returning a pair may now
  return owned arrays, so more callers update in place.
