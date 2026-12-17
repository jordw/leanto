---
section: Fixed
---
- Contract blocks in generated code: past five spec lines, the block said only
  `and N more`, and since lines are strongest first, five proved specs hid a
  tested-only one. Where `leanto gen --proofs` prints a contract block, the
  line now counts what it leaves out: `and 1 more: 1 tested only`.
  The guide now says what `--require-spec` checks: one proved spec per
  function, however weak its statement.
