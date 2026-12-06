---
section: Changed
---
- A host project builds only its own language's backend. New executables
  `leanto-ts`, `leanto-rb`, `leanto-py`, `leanto-go`, `leanto-rs` and
  `leanto-java` (every command, `gen` for that language only) and
  `leanto-init` (`leanto init` with no backend); `leanto` still has all six.
  init.sh runs `leanto-init`, and the scripts init writes run
  `leanto-<lang>`. A cold `init.sh` in a TypeScript project (Lean already
  downloaded, 2 vCPUs) went from 321 s to 208 s. Existing projects keep
  `lake exe leanto` in their scripts until they rerun init (init-rerun.md).
