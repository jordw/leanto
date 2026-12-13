---
section: Fixed
---
- Go: `Nat.Shr` (`>>`) returned 0 for every shift count above 2^32-1, so a
  value of more than 2^32 bits shifted by such a count gave 0 where Lean's
  `n >>> m` is `n / 2^m`. It now returns 0 only when the count is at least the
  value's bit length, and shifts otherwise (rt.go; `natShr_correct` in
  Correctness/Runtime/Go.lean, and tests/go/natshr_test.go).
