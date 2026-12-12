---
section: Fixed
---
- Contract blocks: past five spec lines, the block said only `and N more`,
  and since lines are strongest first, five proved specs hid a tested-only
  one. The line now counts what it leaves out: `and 1 more: 1 tested only
  (`leanto contract`)` (Fixtures/ContractCap.lean, tests/contract/cap.sh).
  The guide now says what `--require-spec` checks: one proved spec per
  function, however weak its statement.
