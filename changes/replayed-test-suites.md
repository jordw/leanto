---
section: Changed
---
- Contributors: a regression case is one line of Lean, `case% f a b` in a
  suite under `Fixtures/Replay/`. leanto translates the suite into all six
  languages, Lean computes the expected results
  (`tests/vectors/Replay.lean` writes `replay.json`), and one generic runner
  per language (`tests/<lang>/replay*`) checks every case. The `regress`,
  `numbers`, `collections` and `semantics` tests moved there; each language
  keeps only what host code observes (panic messages on stderr, argument
  checks, host lookups, threads). See CONTRIBUTING.md, "Add a regression
  case". Lane build checks that every suite lowers from leanto's own LCNF
  stage (`tests/replay/check-early.sh`).
