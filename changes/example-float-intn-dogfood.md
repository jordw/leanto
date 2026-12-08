---
section: Added
---
- The user-facing examples now dogfood the Float and signed fixed-width
  (`Int8`..`Int64`, `ISize`) features in realistic host-shaped code, closing
  the gap where only the synthetic `Fixtures/Replay` cases used them.
  `Examples/Money` gained Float currency conversion, a percentage (interest /
  discount) path, and a wrapping `Int64` cents ledger with truncating splits:
  `roundCents` (a Float number of cents to a whole-cent `Int64`),
  `convertCents` (at a `Float` rate), `percentOf`, `centsAdd`,
  `ledgerBalance`, `splitCharge` / `chargeRemainder`. `Examples/Validators`
  gained fixed-width integer fields: `fitsI8/16/32` (Int64 → IntN →
  Int64 round-trip fits-checks), signed decimal `parseI8/16/32` that reject on
  overflow, `floatToI32` (`Float.toIntN`), `wireCount` / `byteChecksum` (the
  8-bit length/checksum bytes of a frame) and `frameValid`. Every new
  function's expected values are computed by Lean (tests/vectors/Money.lean,
  tests/vectors/Validators.lean, extended with a `bits` field carrying each
  `Float`'s IEEE-754 bits) and replayed in all six languages
  (tests/<lang>/money_* / validators_*). The Rust (tests/lanes/rs.sh) lane
  also proves both the by-value default and `--borrow-params` compile and lint
  clean for the new `Examples.Money` and `Examples.Validators` code.