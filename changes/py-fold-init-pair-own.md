---
section: Fixed
---
- Python: a fold whose initial accumulator is a pair holding a fresh
  growable array (`(s, rt.own(()))`, from in-place pair accumulators)
  now casts it to the accumulator's type, as an empty initial value
  already was; `mypy --strict` typed the array `tuple[Never, ...]` and
  rejected the fold (Fixtures/PairFold.lean).
