---
section: Added
---
- The translation proof covers a `for` loop over a range kept in place, library
  functions with proof parameters the translation erases (such as
  `Array.isEqvAux`), and `xs[i]?`, an enum's `==` and `==` on arrays. In 0.8
  `leanto gen` applies that proof to every function it writes and refuses the
  rest, so the covered forms need no separate check.
