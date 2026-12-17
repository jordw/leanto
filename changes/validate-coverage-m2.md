---
section: Added
---
- Translation is proved for more functions: field access, structure and
  inductive construction, `match` on user types, lambdas and function values,
  calls of helper functions (proved first), arrays, `Except`, char, signed and
  Float literals, and the List and Array primitives. In 0.8 that proof is not
  a separate check: `leanto gen` proves each translation before writing it and
  refuses a function it cannot prove, in every language.
