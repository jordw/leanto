---
section: Added
---
- Rust: function bodies are built as a tree (`Leanto/Backend/RustAst.lean`), checked
  against the IR (`RustCheck.lean`) and printed from the tree when it checks and matches
  the old text exactly (output byte-identical); `rust_eval_eq_ir` proves a checked tree
  evaluates as its IR (`Correctness/Target/Rust/`). A `syn` parse-back
  (`tests/rs-ast`) and the conformance vectors through the tree semantics
  (`leanto-ir-eval --rust-ast`) run in the rs lane. `LEANTO_RS_AST_LOG=<file>` logs
  what happened to each function.
