---
section: Added
---
- Rust: function bodies are built as a tree and printed from it, checked
  against the core before printing (Leanto/Small/RustPrint.lean); a checked
  tree is proved to compute what the Lean definition computes (`rustOK`), and
  a form the tree cannot carry refuses the function with its location and the
  reason. `leanto gen` applies that proof in every language, Ruby and Go
  included.
