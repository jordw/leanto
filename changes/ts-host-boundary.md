---
section: Fixed
---
- TypeScript: a map key with an extra property (a wider host object, legal
  by structural typing) is the same key, as Lean's `==` says, instead of a
  different one (TS audit #3); structure keys now cost about what `bigint`
  keys do (TS audit #18: 100k inserts + lookups 1.0–1.5×, was 4.6–8×).
- TypeScript: invalid host arguments (a `number` for a `Nat`, a negative
  `Nat`, `300n` for a `UInt8`, an unknown tag, a lone surrogate, a missing
  field) are named errors at the boundary, not wrong results (TS audit #15;
  Fixtures/HostBoundary.lean, tests/ts/hostboundary.test.ts).
