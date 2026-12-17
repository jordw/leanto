---
section: Added
---
- Proved end to end, Ruby: `leanto gen` proves each Ruby function from its
  Lean definition to the printed Ruby before writing anything, and refuses a
  form it cannot carry with its location and the reason. Inside generated
  code a `List` is a chain of immutable `Rt::Cons` cells (`nil` is the empty
  list) and an `Option` is `Rt::NONE` or an `Rt::Some`, nested ones included;
  exported signatures, codecs and the ABI are unchanged: the exported wrapper
  converts arguments and results between those and host code's frozen arrays
  and `nil`-or-the-value. The runtime primitives are linked to their proofs
  (Leanto/Small/RbOps.lean, `rbOK`).
- Ruby's persistent map (`PMap`) is proved to keep every version's map across
  updates.
