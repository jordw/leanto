---
section: Fixed
---
- Checking tools no longer pass on unrun work: the `ir` lane fails on any
  refused or not-read case and on any primitive the fixture IR uses but the
  evaluator does not evaluate (the 18 deep/rec cases now run under
  `bin/test --full`, as in the nightly suite); `list_contains`/`list_elem` in
  the IR evaluator refuse elements with no key instead of answering `false`;
  `corpus/eval.mjs` counts errored and no-Lean-results tasks as bad; and the
  primitive check reads `Prim`'s names from Lean itself (two constructors on
  one line, or one taking arguments, are no longer missed) and counts an op
  as printed only by a general printer arm, not a literal-only one.
