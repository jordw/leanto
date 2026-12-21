## What and why

<!-- One change: what it does, and why. -->

## Generated code

<!-- What changes in generated code (the snapshot diff), and why. "None" for a refactor. -->

## Checklist

- [ ] `bin/test` passes (CI checks every proof after merge)
- [ ] Snapshot changes (`bin/test --update`) reviewed and explained above
- [ ] Expected values computed by Lean (`tests/fixtures/small/Vectors.lean`, `tests/fixtures/small/SampleVectors.lean`, `apps/*/vectors/`), not written by hand
- [ ] New cases added in their own files (`tests/fixtures/small/Fixtures/<Name>.lean`, wired into `tests/fixtures/small/fixtures.sh`; a construct leanto cannot translate is rejected at `tests/fixtures/small/Reject.lean` level, never approximated)
- [ ] If specs changed: `leanto check Specs proposals Proofs` (in `dev/`) passes, and `leanto summary Specs proposals Proofs` is pasted below
