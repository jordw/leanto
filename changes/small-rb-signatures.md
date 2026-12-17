---
section: Added
---
- Small core, Ruby: `gen --to rb` also writes RBS signatures, `sig/<module path>.rbs`
  for each module (its types and public functions, under `--rb-namespace` too) and
  `sig/rt.rbs` for the runtime (Small/rb/check.sh runs `rbs validate`, a check that
  each signature matches the Ruby, and the vectors under RBS's runtime type checks).
