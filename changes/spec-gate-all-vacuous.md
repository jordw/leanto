---
section: Added
---
- `--require-spec=all` (`gen --proofs` and `contract`): every spec that
  mentions a public function must be proved, not under assumptions, and not
  vacuous; the error names each spec that is not, with its file and status.
  `--require-spec=one` is spelled out as the default's alias. Fixtures:
  Fixtures/SpecGateAll.lean (passes), Fixtures/SpecGateTested.lean (fails,
  naming the tested-only spec); tests/contract/spec-gate.sh.
- Vacuous specs: a proved spec whose statement says nothing (`∀ n, f n = f n`,
  `True`, `P → P`) is a warning in `leanto check`, `gen --proofs` and
  `contract`, never a failure, and under `--require-spec=all` it does not count
  as proved. Read from the statement's expression (Leanto/Vacuous.lean);
  Fixtures/VacuousSpec.lean, tests/contract/vacuous.sh. `leanto check Specs
  proposals Proofs` of this repository has none.
