---
section: Changed
---
- Tests: Fixtures/MapValues.lean, arrays held in `HashMap` values that host
  code steps and keeps (a room's old log, the old map, a value under two
  keys), checked against Lean in all six languages. Updating such arrays in
  place was measured on samples/TypeScript and not done: within noise
  there (docs/findings.md, "Arrays in map values").
