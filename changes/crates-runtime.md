---
section: Added
---
- Rust: the runtime is packaged for crates.io as `leanto-runtime` (the
  `.crate` attached to each release, and the crate's manifest now carries
  the metadata crates.io requires): `leanto-runtime = "X.Y.Z"` once it is
  published there. Until then, and as what generated `Cargo.toml` writes,
  the git tag form installs it (docs/guide.md). The release publishes it by
  crates.io Trusted Publishing once a maintainer enables it
  (docs/releasing.md, step 6). No generated code changes.
