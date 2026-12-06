---
section: Fixed
---
- `init.sh --ref main` (and `leanto init --ref <branch>`) wrote `rev =
  "main"` into `logic/lakefile.toml`, so the next `lake update` silently
  moved the project to a newer leanto and runtime. A branch is now pinned to
  the commit it names (`git ls-remote`), with a comment saying how to update:
  rerun `init.sh --ref main`, or put a tag or commit in `rev` and run `lake
  update leanto`. Tags and commits are written as given (tests/init/run.sh).
