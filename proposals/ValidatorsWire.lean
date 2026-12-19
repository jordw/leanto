import Examples.Validators

/-!
# Proposed spec: integer fields and frames

`Specs/Validators.lean` covers Luhn and IBAN. This file covers what a wire
parser relies on: exactly which strings `parseInt64` and its narrower forms
accept and with what value, how a count wraps into a signed byte, and when a
frame is valid. Proved in `Proofs/ValidatorsWire.lean`. Proposed, not
adopted: `Specs/` is human-owned. No assumptions: every `String` and `Int`.
-/

namespace Examples.Validators.Spec
open Examples.Validators

/-- The number that the decimal digits `ds` spell (most significant first). -/
def decimalValue (ds : List Char) : Nat := ds.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

/-- `parseInt64` accepts exactly: an optional `-`, then one or more ASCII digits (leading zeros
and `-0` included; no `+`, no spaces) whose value is at most `2^63 - 1`; and it returns that
value, negated after a `-`. So `-2^63` is not read. -/
def parseInt64Exact : Prop := ∀ (s : String) (v : Int),
  parseInt64 s = some v ↔
    ∃ (neg : Bool) (ds : List Char), ds ≠ [] ∧ (∀ c ∈ ds, c.isDigit = true) ∧
      s.toList = (if neg then '-' :: ds else ds) ∧ decimalValue ds ≤ 9223372036854775807 ∧
      v = (if neg then -(decimalValue ds : Int) else (decimalValue ds : Int))

/-- A narrow field reads what the wide parser reads, or nothing: `parseI8`, `parseI16` and
`parseI32` return `some v` exactly when `parseInt64` does and `v` is in their range
(`-2^7 .. 2^7-1`, `-2^15 .. 2^15-1`, `-2^31 .. 2^31-1`). -/
def parseNarrowExact : Prop := ∀ (s : String) (v : Int),
  (parseI8 s = some v ↔ parseInt64 s = some v ∧ -128 ≤ v ∧ v ≤ 127) ∧
  (parseI16 s = some v ↔ parseInt64 s = some v ∧ -32768 ≤ v ∧ v ≤ 32767) ∧
  (parseI32 s = some v ↔ parseInt64 s = some v ∧ -2147483648 ≤ v ∧ v ≤ 2147483647)

/-- `signedByte` is two's-complement wrapping to 8 bits: always in `-128 .. 127`, the identity
on values that fit, and the same for numbers 256 apart. -/
def signedByteWraps : Prop := ∀ n : Int,
  -128 ≤ signedByte n ∧ signedByte n ≤ 127 ∧ (-128 ≤ n → n ≤ 127 → signedByte n = n) ∧
  signedByte (n + 256) = signedByte n

/-- A frame is valid exactly when its count is the payload's true length (so a payload longer
than 127 is never valid: its count would have wrapped), and its checksum is the payload's. -/
def frameValidExact : Prop := ∀ (count checksum : Int) (payload : String),
  frameValid count checksum payload = true ↔
    (payload.length ≤ 127 ∧ count = payload.length ∧ checksum = byteChecksum payload)

/-- The count a sender writes for a payload is accepted for it only when the payload fits a
byte: `wireCount` is the true length iff the length is at most 127. -/
def wireCountFaithful : Prop := ∀ payload : String,
  wireCount payload = payload.length ↔ payload.length ≤ 127

end Examples.Validators.Spec
