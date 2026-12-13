---
section: Added
---
- Correctness/Runtime/Python.lean and Correctness/Runtime/Ruby.lean prove that the Python and Ruby runtimes' integer arithmetic (`//`, `%`, `&`, `abs`, `chr`, the `Nat`/`Int`/`Nat53`/`Int53` helpers, and the fixed-width `sint_div`, `sint_mod`, `sint_pow` and shift amount) equals Lean's operations over the stated host model. Number formatting, floats and JSON are not covered.
