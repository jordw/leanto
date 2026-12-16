---
section: Changed
---
- The IR evaluator's map keys (`Key`) compare with a written-out structural
  `==` (`Key.beq`) instead of the derived one, which is opaque for a nested
  inductive; it gives the same results (tests/lean/KeyBeq.lean), and `Key`
  now has `LawfulBEq`, so `EquivBEq` and `LawfulHashable` follow.
