---
section: Fixed
---
- Java: generated code passes Error Prone's default checks (it had three
  `RedundantControlFlow` warnings, a `continue` at the end of a loop body,
  in `lean/Lean.java`); bin/test's java lane now runs Error Prone over
  every fixture.
- Java: a parameter or local named like a keyword of another target
  language but not of Java keeps its name: `available(…, BigInteger end)`,
  was `end2`.
- `xs[i]?` on a `List` is O(1) in every language (an index into the
  array that holds the list); it was a loop over the first `i` elements
  with a big-integer subtraction each (Fixtures/ListGet.lean).
- Java: generated Javadoc points at the JSON format's documentation by URL
  (docs/java.md, "JSON"), not at `docs/design.md`, which a host project
  does not have.
