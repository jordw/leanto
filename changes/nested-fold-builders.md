---
section: Fixed
---
- TypeScript, Ruby, Python, Java, Go: a list built with `x :: acc` in a
  fold or `for` loop nested in another, onto the outer one's accumulator
  (`xss.foldl (fun acc xs => xs.foldl (fun acc x => x :: acc) acc) []`),
  also when the accumulator is a component of a pair (`(s, out)`), was
  quadratic: every inner fold or loop reversed a copy of the whole
  accumulator on entry and on exit. It is now one builder, reversed once
  (Leanto/InPlace.lean: an inner fold builds onto the outer builder, a
  closed lambda Lean hoisted out of the outer fold is put back, a private
  loop function takes and returns the builder). Ruby, 40,000 elements:
  1.75 s → 0.02 s (`revFlat`), 1.61 s → 0.01 s (`for` loops), 1.35 s →
  0.03 s (the pair shape of samples/Ruby's `run`). Benchmarks
  `perf.revFlat`, `perf.revFlatLoop`, `perf.runEffects`
  (Fixtures/NestedFold.lean; samples/Ruby #1).
