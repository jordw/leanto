---
section: Fixed
---
- `leanto vectors`/`leanto eval` timeout and death reports no longer claim a
  signal death for any exit code above 128: Lean's `wait` returns a bare
  code, so an honest `exit 137` and a `SIGKILL` death are
  indistinguishable; such codes are now reported as plain exits.
- `bin/verify-release`: the PyPI install now installs the files that were
  checked against the release's SHA256SUMS, instead of hashing them and
  then letting pip fetch the same names again unchecked.
- `bin/corpus --set hard`: refused modules are now built and must be
  refused with their recorded reasons (`refusedReasons` in
  `corpus/hard/programs.json`), so a module that starts translating, or is
  refused for a different reason, fails the corpus run.
