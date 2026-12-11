---
section: Added
---
- Contracted exports, M3: a spec whose statement takes an assumption kit's
  `Faults` (a structure `K.Faults` with a `K.Faults.spec`) as a hypothesis is
  `proved under assumptions`, never `proved`; `leanto contract` and the doc
  block name the kit and the faults `Faults.spec` excludes, read from its
  definition. A hypothesis that looks like an environment assumption but
  resolves to no kit reads `proved under assumptions (unresolved: ...)`;
  ordinary preconditions do not count (Fixtures/ContractKits.lean,
  tests/contract/kits.sh, docs/guide.md "Contracts").
