---
section: Fixed
---
- init.sh printed "if leanto printed its usage, leanto … predates leanto
  init: try --ref main" after any usage error of `leanto init` (exit 2),
  even with `--ref main` and when the error was leanto's own (no host
  project found). It now says so only when `--ref` is not `main`, no
  `--leanto-path` is given, and that leanto's `init --help` is not init's
  usage, i.e. when the leanto really predates `init` (tests/init/run.sh,
  with stand-in lakes).
