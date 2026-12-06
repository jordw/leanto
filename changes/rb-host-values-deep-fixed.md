---
section: Fixed
---
- Ruby: values inside host values are checked: structure and union fields
  when host code builds them (`new`, `[]`, `with`), list elements, options,
  pairs, `Except`, maps, `Fin` bounds, `Vector` sizes, invariants, and the
  results of host functions; strings inside them are converted to UTF-8
  (audit/rb #8, #9; tests/rb/host/expect/Nested.lean). Generated code builds
  values with `lean_new`/`lean_with`, unchecked.
- Ruby: a loop whose closures capture its variable ran as a recursion and
  raised SystemStackError at about 10,000 iterations; it is a loop with a
  copy of the variable per iteration (audit/rb #7; expect/Loops.lean).
- Ruby: recursion through a lambda (over a nested inductive with
  `attach.map`) and the JSON codecs continue on a fresh Fiber's stack every
  25 levels: Lean's answer at 100,000 levels, decoding to `MAX_NESTING`
  (now 100,000), encoding at any depth (audit/rb #6, #18;
  expect/Deep.lean).
