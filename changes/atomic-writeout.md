---
section: Fixed
---
- `gen` now stages every generated file and the manifest before touching
  `--out`, renames whole files over their targets, removes stale files last
  and updates the manifest last. A write or rename failure leaves the
  previous generated tree and manifest intact (or a complete subset a rerun
  repairs), never a half-written file or a removed stale file
  (tests/genout/run.sh).
