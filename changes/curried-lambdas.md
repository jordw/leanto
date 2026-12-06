---
section: Fixed
---
- A lambda that returns a lambda (`xs.map fun n => fun k => n + k`), which
  Lean merges into one function of two parameters, is curried again where
  the callee applies it to fewer arguments (`List.map`, a generic user
  function): Python raised `TypeError: <lambda>() missing 1 required
  positional argument: 'k'`, and Ruby generated `xs.map { |n, k| n + k }`.
  Python also no longer builds such closures in a comprehension, where
  every one of them saw the last element (`[lambda b: f(a, b) for a in
  xs]`), and Rust casts a closure stored in a list or array literal, or
  returned from a closure, to `Arc<dyn Fn>` (it inferred `Arc<{closure}>`
  and did not compile; Fixtures/Batch14.lean).
