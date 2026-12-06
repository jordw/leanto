---
section: Changed
---
- `leanto init`'s example (`logic/Logic.lean`) declares `LineItem.qty` a
  `Leanto.Nat53`, so it is a plain number in the host (`qty: 3`, not `3n`, in
  TypeScript), and its doc comment says when to use `Nat53`. Projects
  already initialised are not changed (init keeps files that differ).
