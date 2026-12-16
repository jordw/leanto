---
section: Added
---
- `tests/e2e/coverage.sh` is fast on a rerun: link 1's verdict of each exported
  function is cached on disk, keyed by a SHA-256 of everything it depends on
  (the printed transcription of the function and its callees, its Lean source
  and what that uses, the validator's sources, the library `.olean`s, the
  toolchain), so only what changed is proved again (`gen --e2e-count <dir>`,
  Leanto/E2eCache.lean; `gen --validate` never reads it, and `--e2e-count`
  writes no generated code). Modules run in parallel under a memory cap
  (`-j`, `--mem`), `--lang rs,go` filters the languages, `--raw FILE` writes
  every function's verdict, `--profile` says where the time went, and the report
  gives, per language, Fixtures and each Examples/ module with the count proved
  with no hypothesis and under it. A rerun with nothing changed takes 116 s,
  not 1 h 47 min. `tests/e2e/cache.sh` checks that a changed callee, theorem,
  validator source or library misses the cache.
