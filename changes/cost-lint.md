---
section: Added
---
- `leanto gen` warns about Lean source that is itself accidentally
  superlinear (append-at-end in a loop, list indexing by a varying
  index, rescanning a list every iteration, an array update copied per
  iteration, exponential recursion), located at the declaration and
  naming the cheaper alternative; `--cost-lint=error` makes the hits
  errors (nothing written), `--cost-lint=off` disables the lint, and
  `@[leanto_cost_lint "<reason>"]` opts a justified case out with a
  required reason (docs/costs.md, "Cost lint"; Fixtures/CostLint.lean).
