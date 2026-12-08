---
section: Fixed
---
- Java: a `Float` inside a collection compared by the collection's `BEq`
  used reference equality on the boxed `Double`, so `[0.0].contains
  (-0.0)` was false, `[0.0, 0.0].count (-0.0)` was 0, `[-0.0, 1.0].erase
  0.0` left the `-0.0` behind and `[0.0, -0.0, nan, nan].eraseDups` kept
  both zeros, while Lean says `true` / `2` / `[1.0]` / `[0.0, nan, nan]`.
  `float_eq` now unboxes its operands (`(double) a == (double) b`, as
  `IntN`/`UIntN` comparisons already do), so equality is by value, never
  by reference. Regression: `Fixtures/FloatColl` (List/Array/Option `==`,
  `contains`, `count`, `erase`, `eraseDups` on `0.0`/`-0.0`/`NaN`), and a
  `Float`-inside-a-list shape in the differential fuzz probe.
