---
section: Fixed
---
- Contracts: a spec that bounds an assumption kit by more than its
  `Faults.spec` (`Faults.none`, a constructor or `{ spec with … }`, a field
  condition) was listed with `Faults.spec`'s exclusions; it now reads
  `proved under assumptions (unresolved: kit K beyond its Faults.spec (…))`.
  A function written only in a hypothesis through a spec-module helper
  (`Implies (f x = y) Q`) or a negation (`¬ (f x = y ∧ …)`) was listed as
  constrained; it is now `assumes`, like `f x = y → Q`. `leanto explore
  --record` refuses when the built model is older than its source (it
  would record the old model as current), and `--record` followed by a
  flag no longer takes the flag as the file (Fixtures/Contract.lean,
  Fixtures/ContractKits.lean, tests/contract/records.sh, docs/guide.md
  "Contracts").
