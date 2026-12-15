---
section: Added
---
- Proved end to end, Go: every Go function body is built as a tree
  (`Leanto/Backend/GoAst.lean`) and printed from it, the only body path (a
  form the tree cannot express refuses the function with its location);
  `chkFn` (`GoCheck.lean`) checks a tree against the IR and `go_eval_eq_ir`
  proves a checked tree evaluates as its IR (`Correctness/Target/Go/`).
  `go_end_to_end` (Correctness/EndToEnd/Go.lean) chains the links for each
  function `goE2eOk` accepts; the runtime functions of 34 primitives are
  linked to their proofs (`GoLink`). `gen --to go --validate` labels such a
  function `leanto: proved end to end (Go)`, and `--require-proved` accepts
  it. A `go/parser` parse-back (`tests/go-ast`) and the conformance vectors
  through the trees' semantics (`leanto-ir-eval --go-ast`) run in the go lane.
- Go: a record update `{ s with f := v }` is now the composite literal of
  every field (`T{A: s.A, F: v, …}`), the IR's constructor, where it was a
  copy and an assignment hoisted before the expression.
