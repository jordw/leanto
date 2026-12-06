---
section: Breaking
---
- `leanto init` run again: `--force` no longer replaces your Lean sources,
  specs or proofs (`Logic.lean`, `Specs/`, `Proofs/`): once written they are
  yours, and init reports them as `yours`. It still replaces leanto's own
  files (`bin/logic`, the scripts, CI, the agents block). New file
  `<dir>/.leanto-init.json` (commit it) records the options you gave and
  what init wrote: a later run without the options keeps them, and a file
  of leanto's that still holds what init wrote is brought up to date
  without `--force`. So `init --out <new>` now moves the output in
  `bin/logic` (or package.json's scripts), CI, the AGENTS.md/CLAUDE.md
  block, `.gitattributes` and the linter excludes at once, instead of
  updating `.gitattributes` alone. The "Next" hint names your module's
  import path (a Python src layout too) and your own `@[leanto]` names
  once you have replaced the example. **Migration:** a project set up
  before this has no `.leanto-init.json`, so the first rerun reports
  leanto's files that changed as kept: run `lake exe leanto-init --force
  --no-build` in `logic/` once to bring them up to date (your Lean is not
  touched), then commit `logic/.leanto-init.json`. To change an option you
  gave (`--go-module`, `--package`, ...), give it again, or remove it from
  `options` in that file (tests/init/run.sh).
