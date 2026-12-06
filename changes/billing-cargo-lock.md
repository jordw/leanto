---
section: Fixed
---
- CI: lane apps failed on a clean machine (`no matching package named
  serde_json`, offline): billing's Rust conformance crate had no committed
  Cargo.lock and built `--offline` from a registry nothing had filled.
  `apps/billing/check/rs/Cargo.lock` is now committed and
  `apps/billing/run.sh` fetches it (`cargo fetch --locked`, networked)
  before the `--locked --offline` clippy and tests.
