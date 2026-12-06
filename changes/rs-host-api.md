---
section: Fixed
---
- Rust: an `Ord` coarser than `==` (`compare` by one field) broke Lean's
  ties field by field, so `sort` and `<` disagreed with Lean; such a type
  now has `lean_compare` and no `Ord` (Fixtures/LeanCompare.lean).
- Rust: dropping, `==`, `Ord`, `Hash`, `Debug`, `to_json` and `from_json`
  of a value a million levels deep no longer overflow the stack, and JSON
  decodes at any depth (was 512 levels) in time linear in its depth (was
  quadratic: every level built its path string) (Fixtures/DeepValues.lean).
- Rust: derived `BEq`/`Ord` on recursive and mutual types count as derived
  (a mutual `deriving BEq` gave no `PartialEq`).
- Rust: Lean docstrings of types, structure fields and constructors are
  rustdoc comments.
