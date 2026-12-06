## What and why

<!-- One change: what it does, and why. -->

## Generated code

<!-- What changes in generated code (the snapshot diff), and why. "None" for a refactor. -->

## Checklist

- [ ] `bin/test` passes, twice in a row
- [ ] Snapshot changes (`bin/test --update`) reviewed and explained above
- [ ] Expected values computed by Lean (`tests/vectors/`), not written by hand
- [ ] New unsupported cases added to `Fixtures/Unsupported.lean` with their error
- [ ] If specs changed: `leanto check Specs proposals Proofs` passes, and `leanto summary Specs proposals Proofs` is pasted below
- [ ] a changelog fragment, `changes/<slug>.md`, if users will notice (CONTRIBUTING.md#changelog)
