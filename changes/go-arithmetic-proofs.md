---
section: Added
---
- Correctness: model-based proofs that the Go runtime's `Nat` and `Int`
  arithmetic equals Lean's primitives (`Correctness/Runtime/Go.lean`).
  They cover add, sub, mul, `/`, `%`, pow, shifts, comparisons, and the
  fixed-width and int64 helpers. Shift above 2^32-1 of a big `Nat` returns
  0 in Go but not in Lean (see docs/findings.md, 2026-12-12).
