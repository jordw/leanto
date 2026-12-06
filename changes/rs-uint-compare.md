---
section: Fixed
---
- Rust: `x.toNat < 65536` on a `UIntN` compares `u64`s
  (`u64::from(x) < 65536`); the generated `Nat::from(…) < 65536` failed
  `cargo clippy -D warnings` (`cmp_owned`) (Fixtures/UIntCompare.lean).
