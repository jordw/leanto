---
section: Breaking
---
- Generated code recurses where Lean recurses: the explicit-stack rewrites
  of deep recursion (`Unrecurse`, `Machine`), their proofs and their
  runtime support (Python's `rt.deep` for generated functions, Go's
  `rt.MaxDepth`/`rt.StackChunk`/`rt.DepthError`, Ruby's fresh stacks for
  recursion through a lambda) are removed. leanto targets small functions;
  deep recursion is not a use case, and the output is now a mechanical
  translation of the IR. A direct self call in tail position is still a
  loop, and Lean's `for`/`while` loops stay loops. Past the host's stack,
  an exported function throws a leanto error naming itself: `leanto:
  recursion too deep in <fn> (stack limit of <language>; see
  docs/limitations.md, "Recursion depth")` (`RecursionTooDeepError` in
  TypeScript, Python and Ruby, `Rt.RecursionTooDeepException` in Java). In
  Go and Rust an overflow ends the process. No process's stack size or
  recursion limit is changed (docs/limitations.md, "Recursion depth").
