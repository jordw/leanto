---
section: Fixed
---
- `bin/logic gen` (and `npm run logic:gen`) ran a full `lake build`, so one
  broken proof stopped you regenerating the code. It now builds only the
  rules (`lake build Logic`); `bin/logic check` and CI still build and check
  the specs and proofs. Existing projects get the new script when they rerun
  `leanto init` (see init-rerun.md) (tests/init/run.sh).
