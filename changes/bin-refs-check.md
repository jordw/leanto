---
section: Changed
---
- Per-push CI now fails when a workflow or a `bin/` script calls a `bin/`
  command that does not exist (`tests/workflows/check_bin_refs.py`, run by
  `test.yml` with no build). On the current tree it names the release
  workflow's generated-tree job, which still calls the deleted `bin/gen`;
  it passes once that job is repaired or retired.
