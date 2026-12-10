---
section: Fixed
---
- `Float.round` in TypeScript, Python, Go and Java no longer rounds
  `0.49999999999999994` (the largest double below `0.5`) up to `1.0`: the
  runtimes computed `floor(x + 0.5)`, which double-rounds there. They now
  compare the exact fractional part with `0.5`, as C's `round` (Lean's)
  does, keeping half away from zero. Boundary cases (just below each
  half, `2^52` edges, `NaN`, `±Inf`, `-0.0`) are in
  `Fixtures/Replay/FloatRound.lean`, replayed in every language against
  Lean's results.
