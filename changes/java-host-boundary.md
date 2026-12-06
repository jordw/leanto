---
section: Breaking
---
- Java: exported functions check the arguments host code passes, and public
  records their components, at any depth (list elements, options, pairs,
  map keys and values): a negative `Nat`, a `UInt8`/`UInt16`/`UInt32` out of
  range, a surrogate `Char`, a `String` with a lone surrogate, a `Fin n`
  field out of range, a `Vector` of the wrong size, or null now throws
  `IllegalArgumentException` (`NullPointerException` for null) naming where
  it was passed, instead of giving a result Lean cannot (`natFact(-1)` was
  `false` for a theorem true of every `Nat`). Generated code calls the
  unchecked body (`f_unchecked`). Migration: pass Lean values (decode
  untrusted input with the generated codecs); catch these where host input
  is not validated yet (Fixtures/JavaHost.lean, tests/java/HostChecksTest.java).
- Java: a definition that returns a function written with `fun`
  (`def adder (k : Nat) : Nat → Nat := fun x => x + k`) is exported returning
  one: `adder(k)` is a `Function<BigInteger, BigInteger>` (two curried
  parameters a `BiFunction`…). A definition by pattern matching keeps its
  arguments. Migration: `adder(k, x)` → `adder(k).apply(x)`.
- Java: `Codec.decode` accepts JSON nested up to 100,000 arrays and objects
  (was 512; the system property `leanto.maxJsonDepth` changes it), decoding
  a document deeper than 200 levels on a thread with a 1 GiB stack; `encode`
  throws `IllegalArgumentException` for a value whose JSON would nest deeper
  than that. Migration: none, unless you relied on the 512 limit
  (`-Dleanto.maxJsonDepth=512` keeps it).
- Java: records of recursive types implement `leanto.rt.Rt.Deep` (a method
  `leanto$components()`) and override `equals`, `hashCode` and `toString`
  with loops (same equality and text; different hash codes). Migration:
  none, unless you stored hash codes.
- Java: the runtime's `Rt.inList(xs, in)`, `inMap`, `inOption`, `inPair` and
  `inResult` overloads without a `what` argument are gone. Migration:
  regenerate; call the overloads taking a `what` string.
