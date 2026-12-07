---
section: Changed
---
- Internal: Go and Rust now consult one shared primitive-result-type table
  (`Leanto/Backend/Common.lean` `primRule`/`primRuleTy`) for the
  argument-dependent primitives too (fold/zip/pair/map/option extraction,
  `panic`, references), not just the constant-result ones. Each backend keeps
  only its own argument typing and its terminal fallback, so the two
  backends' hand-written tables cannot drift. Generated code is unchanged.