---
section: Changed
---
- The Float support's NaN handling now matches Lean exactly: Lean has one
  NaN (0x7ff8000000000000), and its `Float.ofBits` (and so its JSON decoder)
  canonicalises a non-canonical payload at once. The runtimes canonicalise a
  NaN at JSON decode, in `Float.ofBits`, and in `sqrt`/`floor`/`ceil`/`round`/
  `abs`/`min`/`max`/`pow`, so a payload can no longer leak through `toBits`.
  `Float.pow` of a negative base with a non-integral exponent returns `NaN`
  in every language (Python's `math.pow` and Ruby's `**` used to raise), and
  Ruby's `Float.ofNat`/`ofInt` round the band past `Float::MAX` correctly
  instead of returning `∞`. `Float.toInt8`..`toInt64` are rejected with a
  located error (their signed fixed-width results have no Core IR type),
  and the Float primitive result types live in the shared
  `Common.constPrimTy` table. The fuzz/replay protocol sends Float inputs as
  their raw IEEE-754 bits, so non-canonical NaN payloads are exercised.
