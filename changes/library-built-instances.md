---
section: Fixed
---
- An instance assembled from standard-library pieces is no longer taken
  for the builtin one. `max`/`min` through `maxOfLe`/`minOfLe` over a
  reversed `≤`, and `List.contains`/`List.elem` through `beqOfOrd` and
  `Ord.on` (equality mod 10, case-insensitive strings), were emitted as the
  structural primitives and gave the opposite answers. A primitive now
  ignores its instance only when it is the one Lean infers for the type
  (`isDefaultInst?`); otherwise the generic definition, which uses the
  given instance, is lowered. Cases are in `Fixtures/LibraryInstances.lean`,
  replayed in every language.
- A `HashMap`/`HashSet` with a builtin key type (`String`, `Nat`, …) under
  a non-default `BEq`, hand-written or built from library pieces, is
  refused with a hint for that case (key the map by the normalized value);
  a `beqOfOrd` key equality used to be accepted and compared structurally.
- Python API JSON: integers parse as plain `int` again. The per-integer
  `int` subclass added for exact error text cost about 470 MB per million
  integers; the error text is unchanged.
