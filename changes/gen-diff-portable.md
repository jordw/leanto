---
section: Fixed
---
- `bin/gen-diff` no longer needs GNU cp: it copies generated paths with a
  plain `cp -Rp` into pre-created parents (no `cp -a --parents`, which
  stock macOS rejects), and copies the `.lake` tree with
  `cp -a --reflink=auto` only when a one-off probe shows this cp supports
  it, else through a tar pipe (`LEANTO_GEN_DIFF_NO_REFLINK=1` forces the
  plain paths). `bin/gen` and `bin/test` scratch directories now use the
  `mktemp -d <template>` form both GNU and BSD mktemp take.
