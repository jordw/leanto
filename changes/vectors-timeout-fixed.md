---
section: Fixed
---
- `leanto vectors` and `leanto eval`: a Lean program that dies or hangs
  (for example a function building a list of `2^64` elements) was blamed on
  a missing `Leanto.EncodeJson`. It is now reported with its real exit
  code/signal (vectors also names the function and draw), and both commands
  gained `--timeout SECONDS` (default 120, 0: no limit) that kills it.
