---
section: Breaking
---
- Removed: the end-to-end coverage harness, its on-disk verdict cache and the
  counting mode that fed it. There is no proved/tested-only split to count any
  more: `leanto gen` proves every function it writes, from the Lean definition
  to the generated code, and refuses a function it cannot prove (with its
  location and the reason) instead of writing it unproved.
