---
section: Fixed
---
- Release: the crates.io job no longer unpacks the release `.crate` for
  `cargo publish`, which re-packaged it into different bytes (a re-packaged
  `leanto-runtime` crate hashes differently from the released one, so
  crates.io would have held a file `dist/SHA256SUMS` does not name).
  `bin/crates-upload` now PUTs the packed `.crate` bytes themselves to
  crates.io's publish API, after checking their sha256 against the
  released `SHA256SUMS` (docs/releasing.md, step 6). No generated code
  changes.
- Docs: Rust generated with `--runtime package` in 0.6.0 does not resolve
  — that tag predates the `leanto-rt` → `leanto-runtime` rename, so it
  names no `leanto-runtime` package, and crates.io has no such version
  either. The form needs a release containing the rename (0.7.0); until
  then use the default `--runtime file` for Rust (README.md,
  docs/guide.md, "Install the runtime").
