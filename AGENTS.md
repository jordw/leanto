# Working on leanto (for coding agents)

Read [CONTRIBUTING.md](CONTRIBUTING.md) first: layout, what `bin/test`
checks, specs and proofs. This file adds the rules agents keep needing.

## The promise

Generated code behaves exactly like the Lean it came from.
- Every expected value comes from Lean (`#eval`, `tests/fixtures/small/Vectors.lean`,
  `tests/fixtures/small/SampleVectors.lean`, `tests/vectors/*.json`),
  never from a person or a model. Don't type an expected number into a test.
- If leanto can't translate something faithfully, it rejects it with a
  location and a reason. Never generate approximately-right code.
- Never hand-edit generated code (`*/gen/`, anything leanto writes):
  change the generator (`Leanto/Frontend/`, `Leanto/Core/`, `Leanto/Backend/<Language>/`) and regenerate.
- A fix in translation (`Leanto/Frontend/Translate.lean`, `Leanto/Core/Core.lean`) beats a
  fix in one printer; add a `tests/fixtures/small/Fixtures/` case that runs in all six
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
  are skipped, unchanged lanes are reused).
- Before handing over: one `bin/test` (fast) on the committed tree, then
  commit. CI runs the full suite with every proof checked on every push to
  main (`verify.yml`); if it fails, fix it with a new commit.
- Per-push CI (`test.yml`) stays short, about a minute, and builds
  nothing. A check that takes longer goes in a lane (local `bin/test`) or
  in `verify.yml` (on pushes to main, nightly, and by hand), never in `test.yml`.
- Don't create git repositories or large scratch files inside the
  worktree; use `$TMPDIR`. Before reporting, delete any `.lake/test.*`
  left behind: nested repos there stop your work from being collected.
- What you learned goes in the commit message, not in a doc. No
  changelog fragments: CHANGELOG.md is written at release.
- A new test or fixture goes in files of its own (CONTRIBUTING.md, "A
  regression test or a new fixture"), so parallel branches don't conflict.

## Reporting

Say plainly what changed, what you verified (the command and its result),
and what you didn't verify. A guess is labelled as a guess. If you found a bug
outside your task, report it with a minimal repro and don't fix it in passing.
