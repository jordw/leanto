# Working on leanto (for coding agents)

Read [CONTRIBUTING.md](CONTRIBUTING.md) first: layout, what `bin/test`
checks, specs and proofs. This file adds the rules agents keep needing.

## The promise

Generated code behaves exactly like the Lean it came from.
- Every expected value comes from Lean (`#eval`, `tests/vectors/*.lean`),
  never from a person or a model. Don't type an expected number into a test.
- If leanto can't translate something faithfully, it rejects it with a
  location and a reason. Never generate approximately-right code.
- Never hand-edit generated code (`*/gen/`, anything leanto writes):
  change the generator (`Leanto/Small/`) and regenerate.
- A fix in translation (`Leanto/Small/Translate.lean`, `Core.lean`) beats a
  fix in one printer; add a `Small/Fixtures/` case that runs in all six
  languages.

## Human-owned files

- `Specs/` belongs to people. Don't change it unless your brief names
  an approved adoption. Propose specs in `proposals/` (see proposals/README.md).
- Don't weaken a check, mark a spec `@[leanto_unproved]`, add `sorry`, or
  delete a failing test to make things pass. Report it instead.

## Process

- Work and commit on local `main`, one commit per logical step, with
  messages that say what changed and why. Don't push; whoever started you
  lands your work.
- Before your final checks: `git fetch origin main && git merge origin/main`.
  Resolve conflicts by keeping both sides' intent. Generated code is not
  committed; the tests generate it.
- While working: `bin/test --lang <lane>` (fast: the kernel's proof checks
  are skipped, unchanged lanes are reused). Never two test runs on this
  machine at once; after stopping a test task, `docker stop` its container.
- Validate once: commit, then one `bin/test --verify --stamp` on the clean
  tree (after a merge, `bin/test --update`, commit what it rewrote, then
  `bin/test --verify --stamp`). It commits `.verified`, the stamp the per-push CI
  checks instead of running the suite (CONTRIBUTING.md, "The verification
  stamp"). Any later commit, a merge included, needs a new stamp. Never
  write or edit `.verified` by hand. Don't repeat a passing run.
- Per-push CI (`test.yml`) stays short, about a minute, and builds
  nothing. A check that takes longer goes in a lane (local `bin/test`) or
  in `slow.yml` (scheduled and by hand), never in `test.yml`.
- Don't create git repositories or large scratch files inside the
  worktree; use `$TMPDIR`. Before reporting, delete any `.lake/test.*`
  left behind: nested repos there stop your work from being collected.
- Record what you learned: a dated entry in
  [docs/findings.md](docs/findings.md). No changelog fragments: CHANGELOG.md
  is written at release.
- A new test or fixture goes in files of its own (CONTRIBUTING.md, "A
  regression test or a new fixture"), so parallel branches don't conflict.

## Reporting

Say plainly what changed, what you verified (the command and its result),
and what you didn't verify. A guess is labelled as a guess. If you found a bug
outside your task, report it with a minimal repro and don't fix it in passing.
