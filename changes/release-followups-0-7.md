---
section: Fixed
---
- Contracts: a kit bound passed to a spec-module helper (`Under
  K.Faults.none p`) was read outside the hypothesis, so the kit was listed
  with `Faults.spec`'s exclusions; helpers are now read with their
  arguments in place for kits too, and `¬ p` makes `p` a hypothesis
  (Fixtures/ContractKits.lean `viaArg`, `viaArgNone`).
- Contracts: a refined parameter whose type is longer than Lean's 120-column
  printer width wrapped inside the doc block, leaving lines outside the
  comment (Rust, Ruby and Go output did not compile or parse). Block lines
  are now always one comment line (Fixtures/Contract.lean `wide`).
- `gen --check` reports a committed block that would no longer be generated
  (in a file now written without one, or in a file no longer written).
- `explore --check <dir>` and `--records <dir>` report a `.json` file that is
  not JSON or a record that does not decode (they skipped both); only JSON
  that is not a record is skipped. `explore --record` writes atomically.
- JSON codecs, all six languages: a `Unit` value's error says `expected null`
  and a boxed `Option`'s says `expected an object {"some": ...}`, as Lean's
  decoders do (they said `null (Unit)` and `null or {"some": ...}`). In API
  JSON, a number in a `Unit` field is named as Lean writes it (TypeScript
  said "got an object"; Go, Java and Rust printed a double, `0e-11` as `0`).
- Java, API JSON: naming a number with a huge negative exponent was
  quadratic in the exponent's length (11 s for a million digits); it is now
  linear.
- `bin/crates-upload`: a 200 whose JSON lists `errors` fails instead of
  being reported as published, and a failed or lost upload (a rerun's
  "already exists" included) succeeds only when crates.io holds the
  version with this .crate's sha256.
- `leanto explore`: the fingerprint set stored the fingerprint 0 as 1, so
  two states with those fingerprints were one, and the second was never
  expanded; a model whose state is a bare `Nat` (where `hash` is the
  identity) missed everything past its state 1 and reported the property
  held. 0 is now kept apart (Fixtures/ExploreFingerprint.lean).
