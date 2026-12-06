---
section: Fixed
---
- Java: `equals`, `hashCode` and `toString` of a value of a recursive type
  nested thousands of levels deep overflowed the stack (at 1,000 levels on
  a 512 KB thread stack, for instance in a `HashSet`); toJson and fromJson
  did from 3,000 levels (tests/java/DeepValuesTest.java, at 100,000).
  Decoding a deep document built its JSON path per level (quadratic); a
  `DecodeError` now collects the path as it unwinds.
- Java: a host list inside a value of a type parameter (`Box<A>`, a generic
  function's `Pair<A, B>`) was kept, so later host changes reached the Lean
  value; it is copied like the others.
- Java: `Nat` division and modulo compute on `long`s when both operands fit
  (about 6% faster on the audit's Collatz benchmark).
