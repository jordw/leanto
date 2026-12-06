---
section: Changed
---
- `bin/test` runs in lanes (`tests/lanes/<lane>.sh`): lane build (lake
  build, specs, generation, snapshots) first, then the other lanes in
  parallel in one dev container, each with its log in `.lake/lanes/`; a
  failed lane prints its name, step and the end of its log. `--lang ts[,rb]`
  runs build and those lanes only; `--full` adds the RBS-checked Ruby tests,
  billing in all six languages, `go vet`/`staticcheck` and perf. Generation
  is one `leanto batch` process per module (`leanto batch <file>`: many
  commands on one module, imported and lowered once), and the vectors are
  rerun only when their inputs change. Scratch files moved out of the
  repository (`mktemp -d -t leanto-test.XXXXXX`). CI runs a build job, then
  one job per lane.
