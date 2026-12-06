---
section: Changed
---
- `!=` on a type whose equality is derived or decidable (`xs.filter
  (·.id != id)`) compiles to a plain `!=`, not a call through a `BEq`
  dictionary built per call (samples/Python F12), in every language.
