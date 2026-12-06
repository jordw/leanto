---
section: Fixed
---
- TypeScript and Go: a consuming entry point treated the arrays of an
  argument it does not consume as its own, so it could hand the host's
  array back as part of its result (`carry (s t : Log) := (step s, t)`:
  `carryConsume(s, t, e)[1].log` was `t.log`). The guide says such a
  result may be passed to a consuming function in turn, which then changed
  the array the host still held in `t`. An argument a consuming function
  does not consume now owns nothing: its arrays in the result are copied,
  so every place of the result holds an array of its own
  (Fixtures/HostStepDup.lean, which also covers one array in two places of
  a result).
