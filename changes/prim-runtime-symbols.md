---
section: Added
---
- `bin/test` checks that every primitive the lowering can emit has a symbol in
  each language's runtime (or is printed inline), and fails with the op and the
  language when one is missing: a primitive missing from a runtime used to fail
  only when the generated line ran, or at host compile time (`tests/prims/check.py`,
  lane build). The check reads the op set from the typed `Prim` (Leanto/IR/Prim.lean),
  so it finds the two `_owned` ops that the old string scan missed.
