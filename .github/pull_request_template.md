## What and why

<!-- One change: what it does, and why. -->

## Generated code

<!-- What changes in generated code (the snapshot diff), and why. "None" for a refactor. -->

## Checklist

- [ ] `bin/test --verify --stamp` passes once on the clean tree (it stamps `.verified`; AGENTS.md has the process)
- [ ] Snapshot changes (`bin/test --update`) reviewed and explained above
- [ ] Expected values computed by Lean (`Small/Vectors.lean`, `Small/SampleVectors.lean`, `apps/*/vectors/`), not written by hand
- [ ] New cases added in their own files (`Small/Fixtures/<Name>.lean`, wired into `Small/fixtures.sh`; a construct leanto cannot translate is rejected at `Small/Reject.lean` level, never approximated)
- [ ] If specs changed: `leanto check Specs proposals Proofs` (in `dev/`) passes, and `leanto summary Specs proposals Proofs` is pasted below
