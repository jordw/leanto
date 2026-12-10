---
section: Breaking
---
- Rust: the runtime crate is renamed from `leanto-rt` (lib `leanto_rt`) to
  `leanto-runtime` (lib `leanto_runtime`), matching the npm, PyPI and gem
  names; it is still installed as a Cargo git dependency at the release
  tag, not from crates.io. Regenerate, or rename the dependency by hand:
  `leanto-rt = { git = "https://github.com/jordw/leanto", tag = "v<version>", default-features = false }`
  becomes `leanto-runtime = { git = "https://github.com/jordw/leanto", tag = "v<version>", default-features = false }`
  (keeping `features = ["bigint"]` if present). Generated code now says
  `pub use leanto_runtime as rt;`, so host code using `<crate>::rt` is
  unchanged; code that named `leanto_rt::…` directly should use
  `leanto_runtime::…` or the `rt` alias. `--runtime file` is unaffected.
