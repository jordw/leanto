---
section: Added
---
- Java: proved end to end. Every function body is built as a syntax tree
  (Leanto/Backend/JavaAst.lean) and printed from it, the only body path; a
  body the tree cannot carry is refused with a location and a reason. A
  checker (`chkFn`) proved sound against the IR evaluator
  (`java_eval_eq_ir`), 298 primitives linked (the fixed-width unsigned operations, bitwise ones included, the signed ones and their conversions at every width, the `double` operations and its conversions to `Int8`..`Int64` and from decimal literals, `Nat53` and `Int53`, and the list and array functions that take a closure, merge sort among them) to the runtime methods the
  generated code calls (`javaLink_of_linked`), and `java_end_to_end`
  (Correctness/EndToEnd/Java.lean). `gen --to java --validate` labels a
  function `leanto: proved end to end (Java)`, and `--require-proved` accepts
  Java. The generated Java is unchanged (byte-identical for Fixtures).
