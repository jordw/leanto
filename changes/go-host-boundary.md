---
section: Fixed
---
- Go: exported functions check what the host passes in, also nested in
  structures, lists, options, pairs, maps and host functions' results:
  invalid UTF-8, a rune that is no scalar value, a `nil` union, a
  `Nat53`/`Int53` out of range panic with `*rt.InvalidValueError` naming
  the argument, instead of breaking Lean's theorems or failing later
  (audit/go G10, G14). Slices are copied when the result may keep them, so
  a host writing to its slice afterwards no longer changes a returned
  value (G18). Recursion left on the goroutine's stack (through a lambda)
  continues on a new goroutine every 4,096 calls and panics with a
  recoverable `*rt.DepthError` past `rt.MaxDepth` instead of ending the
  process (G11). Fixtures/GoHost.lean, tests/go/gohost_test.go.
