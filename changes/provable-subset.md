---
section: Added
---
- The provable subset (docs/provable-subset.md): a rule on the Lean source
  saying which functions leanto means to prove. `leanto list --subset
  <Module>` reports, in seconds and without generating, each exported
  function in or out, with the location, the construct and what to write
  instead; `gen --validate`, `leanto validate` and `--require-proved` now say
  whether a function not proved is outside the subset or in it and not
  proved yet (a gap in leanto). No label or refusal changes.
