---
section: Added
---
- Proved end to end, TypeScript and Rust: one proof per function chains every
  link for each function `leanto gen` accepts (`jsOK` in Leanto/Small/ToJS.lean,
  `rustOK` in Leanto/Small/RustPrint.lean's operations). Proving is not
  opt-in any more: `gen` refuses, with each function's location and reason,
  any function it cannot prove, and writes nothing for that module. That
  covers every language, including Python, Ruby, Go and Java. The optional
  `--proofs ... --require-spec` check is a separate, business-spec gate: it
  asks whether your specs prove what the function must do, not whether the
  translation is proved.
