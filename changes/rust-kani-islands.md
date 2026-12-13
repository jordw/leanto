---
section: Added
---
- Rust runtime: the `Nat53`/`Int53` arithmetic (saturating add, subtract and multiply, negation, the conversions) is checked by Kani against Lean's meaning, over every input (`tests/kani/`, job `kani` in `slow.yml`). The runtime's code is unchanged; division and remainder are not proved yet.
