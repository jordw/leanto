---
section: Changed
---
- Per-push CI takes about a minute: it checks `.verified`, a stamp that
  `bin/test --stamp` commits when every lane passed on a clean tree (the
  git tree hash without the stamp, the lanes, the image and tool versions),
  and runs a few build-free checks. The full suite, the generated-tree
  artifact, long fuzzing, perf and the corpus run in the scheduled
  `slow.yml`; the demo site deploys from its nightly run and the release
  workflow generates the tree it attaches. `bin/fuzz` reports a case that
  hangs (`--case-timeout`, 30 s) with its language, seed and repro instead
  of waiting, and `bin/test` stops a lane after `LEANTO_LANE_TIMEOUT`.
