---
section: Changed
---
- Tests: the expected values of the examples, lib and classes tests (six
  languages each), of the TS and Rust update-timing tests and of a Python
  ownership test come from Lean, as replayed cases
  (`Fixtures/Replay/{Cart,Spike,Lib,Classes,Updates,Aliasing}.lean`), not
  typed by hand; tests/host's Shop values are `#guard`ed in its Lean source.
  Lean agreed with every value replaced. What stays in the per-language
  tests is what host code sees (enum shapes, a host-built `BEq` dictionary,
  stack depth on 10^6 elements, timing). The Core IR checker
  (tests/ir/Eval.lean) reads the new cases.
