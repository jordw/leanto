---
section: Fixed
---
- TypeScript and Java: `Float.pow (-1.0) nan` returned `1`; it is `NaN`,
  as Lean's C `pow`. `Float.pow 1.0 nan` and `Float.pow (-1.0) (±inf)`
  return `1` and stay so (`Fixtures/Replay/Float.lean`).
