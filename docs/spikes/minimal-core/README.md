# Minimal-core trial (WIP, interrupted 2026-12-16)

Status: unfinished. The session was closed before the measurements.

Done (branch trial-minimal-core):
- `LEANTO_MINIMAL_CORE` switch (unset: unchanged; `1`/`spec`: approach (a), one
  copy of Lean's definition per call site with captured locals as parameters
  and the lambda written in place, recursion becomes a self tail-call loop;
  `2`/`generic`: approach (b), the existing fallback compiles one generic
  `List.find?`/`List.any`/`List.filterTR` taking the function).
  Code: Leanto/Lower/Expr.lean (`lowerSpecCall`, `specBodyOf`, `primOf?`),
  Leanto/Lower/Basic.lean, Leanto/Lower.lean; bin/test and bin/gen pass the variable.
- Fixtures/MinimalCore.lean + replay suite `minimalCore`; Fixtures/MinimalCoreBench.lean
  (perf.mcFilter/mcFind/mcAny/mcRaft, benches.tsv here).
- Fixtures.MinimalCore generates in all six languages in all three modes (no errors).
  Line counts (TS): off 458, (a) 949, (b) 458 + 90 in Lean.ts.

Not done: six-language test run with the switch on (started, stopped), the
`bin/gen-diff` byte-identical check, coverage (A), timings (B), the final
report and classification. Partial data in notes/: part C quotes
(firstMultiple before/after, 6 languages; the Ruby "before" quote is the
public wrapper, not the LeanImpl body), runtime lines (≈114 over six
runtimes: ts 26, py 16, rb 25, java 16, go 19, rs 12), proof lines specific
to the three (≈706, notes/proof-lines.txt), and the scripts used.
Observations: the cost lint now reports false positives inside copies (with
Lean's library location); Rust copies clone each element (`a[i].clone()`)
and cons onto the accumulator.
