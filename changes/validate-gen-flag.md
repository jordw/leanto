---
section: Breaking
---
- Removed: the opt-in translation check and its per-function verdict command.
  `leanto gen` now always proves a function's translation before writing it
  and refuses the function, with its location and the reason, if it cannot;
  there is no tested-only output and no flag to ask for the check. The
  generated code carries the proof statement in its contract block when
  `--proofs` is given.
