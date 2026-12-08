import Leanto

/-!
# Validators: Luhn and IBAN check digits

* **Luhn** (credit card numbers, IMEIs): from the rightmost digit, double
  every second digit (subtracting 9 when that exceeds 9) and sum; the
  number is valid when the sum is a multiple of 10. `luhnCheckDigit` is the
  digit to append to make a number valid.
* **IBAN** (ISO 13616): two letters (the country), two check digits, then
  up to 30 letters and digits. Spaces are ignored and lower case is read as
  upper case. The check moves the first four characters to the end, reads
  letters as 10..35 (`A` = 10), and requires the resulting number to be 1
  modulo 97. Lengths per country are not checked.
-/

namespace Examples.Validators

/-- The value of a decimal digit character. -/
@[leanto] def digitVal (c : Char) : Nat := c.toNat - '0'.toNat

/-- A decimal digit as a character (`d < 10`). -/
@[leanto] def digitChar (d : Nat) : Char := Char.ofNat ('0'.toNat + d)

/-! ## Luhn -/

/-- Luhn's doubling: `2d`, minus 9 when that has two digits. -/
@[leanto] def luhnDouble (d : Nat) : Nat :=
  if 2 * d > 9 then 2 * d - 9 else 2 * d

/-- The Luhn sum of digits given rightmost first; `double` says whether the
first of them is doubled. -/
@[leanto] def luhnSum : List Nat → Bool → Nat
  | [], _ => 0
  | d :: ds, double => (if double then luhnDouble d else d) + luhnSum ds (!double)

/-- A nonempty string of decimal digits whose Luhn sum is a multiple of 10. -/
@[leanto] def luhnValid (s : String) : Bool :=
  let cs := s.toList
  !cs.isEmpty && cs.all Char.isDigit && luhnSum (cs.reverse.map digitVal) false % 10 == 0

/-- The digit that makes `s ++ [d]` Luhn-valid (for a string of digits). -/
@[leanto] def luhnCheckDigit (s : String) : Char :=
  digitChar ((10 - luhnSum (s.toList.reverse.map digitVal) true % 10) % 10)

/-! ## IBAN -/

/-- A letter or digit's value in the IBAN check: `0`–`9` are 0–9, `A`–`Z` are 10–35. -/
@[leanto] def ibanValue (c : Char) : Nat :=
  if c.isDigit then digitVal c else c.toNat - 'A'.toNat + 10

/-- The number spelled by the characters (each letter two decimal digits)
modulo 97, computed digit group by digit group. -/
@[leanto] def mod97 (cs : List Char) : Nat :=
  cs.foldl (fun r c => if c.isDigit then (r * 10 + digitVal c) % 97 else (r * 100 + ibanValue c) % 97) 0

/-- Upper case, without spaces. -/
@[leanto] def normalize (s : String) : List Char :=
  (s.toList.filter (· != ' ')).map Char.toUpper

/-- Is `s` an IBAN with correct check digits? -/
@[leanto] def ibanValid (s : String) : Bool :=
  match normalize s with
  | c1 :: c2 :: d1 :: d2 :: bban =>
    c1.isUpper && c2.isUpper && d1.isDigit && d2.isDigit &&
    !bban.isEmpty && bban.length ≤ 30 && bban.all (fun c => c.isDigit || c.isUpper) &&
    mod97 (bban ++ [c1, c2, d1, d2]) == 1
  | _ => false

/-- The two check digits for a country code and a BBAN (both upper case). -/
@[leanto] def ibanCheckDigits (country bban : String) : String :=
  let r := mod97 (bban.toList ++ country.toList ++ ['0', '0'])
  let d := 98 - r
  String.ofList [digitChar (d / 10), digitChar (d % 10)]

/-! ## Fixed-width integer fields

`parseI8`/`parseI16`/`parseI32` read a signed decimal field into a
fixed-width integer, **rejecting** a value that would not fit — a wire
validator never lets a length or offset wrap silently. `fitsI*` are the
same check as an `Int64` → `IntN` → `Int64` round trip: narrowing truncates
and widening sign-extends, so the trip recovers the value only when it
never left the range. `wireCount` and `byteChecksum` fold a payload down to
the one-byte width a frame's header carries, and `Float.toInt32` shows the
`Float → IntN` conversion a host-side (external) caller brings in.
-/

/-- `v` fits the signed `Int8` range: `Int64.toInt8` truncates and
`Int8.toInt64` sign-extends, so `v.toInt8.toInt64 == v` only when `v` is
`-128..127` (`(128 : Int64).toInt8.toInt64 = -128 ≠ 128`). -/
@[leanto] def fitsI8 (v : Int64) : Bool := v.toInt8.toInt64 == v

/-- `v` fits the signed `Int16` range. -/
@[leanto] def fitsI16 (v : Int64) : Bool := v.toInt16.toInt64 == v

/-- `v` fits the signed `Int32` range. -/
@[leanto] def fitsI32 (v : Int64) : Bool := v.toInt32.toInt64 == v

/-- The `Int64` value of a decimal digit character (`digitVal c`). -/
@[leanto] def digitI64 (c : Char) : Int64 := Int64.ofNat (digitVal c)

/-- Accumulate decimal digits (leading digit first) into a non-negative
`Int64`. `none` on a non-digit, or when the value would overflow `Int64`
(`Int64.ofNat` wraps out of range, so the bound is checked before each
step: reject `A * 10 + d > Int64.maxValue` rather than let it wrap). -/
@[leanto] def accI64 (A : Int64) : List Char → Option Int64
  | [] => some A
  | c :: cs =>
    if c.isDigit then
      let d := digitI64 c
      if A > (Int64.maxValue - d) / 10 then none
      else accI64 (A * 10 + d) cs
    else none

/-- A signed decimal integer as `Int64`: an optional leading `-` then a
non-empty digit string. `none` on an empty string, a lone `-`, a non-digit,
or an overflow past `Int64.maxValue`. (`Int64.minValue` cannot be spelled
because the magnitude is read as a non-negative `Int64`; never an issue for
the fixed-width fields below, whose magnitudes are far smaller.) -/
@[leanto] def parseInt64 (s : String) : Option Int64 :=
  match s.toList with
  | [] => none
  | '-' :: rest => if rest.isEmpty then none else (accI64 0 rest).map (-·)
  | cs => accI64 0 cs

/-- A signed decimal field as `Int8`, `none` when it does not fit (±127). -/
@[leanto] def parseI8 (s : String) : Option Int8 :=
  (parseInt64 s).bind fun v => if fitsI8 v then some v.toInt8 else none

/-- A signed decimal field as `Int16`, `none` when it does not fit (±32767). -/
@[leanto] def parseI16 (s : String) : Option Int16 :=
  (parseInt64 s).bind fun v => if fitsI16 v then some v.toInt16 else none

/-- A signed decimal field as `Int32`, `none` when it does not fit. -/
@[leanto] def parseI32 (s : String) : Option Int32 :=
  (parseInt64 s).bind fun v => if fitsI32 v then some v.toInt32 else none

/-- Read a wire `Int32` from a host `Float` magnitude: `Float.toInt32`
truncates toward zero, maps NaN to 0 and clamps at `±2^31`. -/
@[leanto] def floatToI32 (x : Float) : Int32 := Float.toInt32 x

/-- The 8-bit wire count of `payload`: its length narrowed to `Int8` (wraps
past 127), the byte a frame's header actually carries (`frameValid` then
rejects a mismatch). -/
@[leanto] def wireCount (payload : String) : Int8 := Int64.ofNat payload.length |>.toInt8

/-- A one-byte additive checksum of a payload's digit values: the running
`Int64` sum narrowed to `Int8` (truncating), the signed byte a wire carries
and a validator compares — without a `mod`, so a long payload's checksum
wraps, not errors. -/
@[leanto] def byteChecksum (payload : String) : Int8 :=
  let sum := payload.toList.foldl (fun acc c => acc + digitI64 c) 0
  sum.toInt8

/-- A fixed-width frame is valid when the 8-bit `count` matches the payload's
length and the 8-bit `checksum` matches `byteChecksum` of the payload.
`count`/`checksum` are `Int8` (the wire's bytes), so a count of `-1` (the
wrapped length of a 255-char payload) is the real byte; the length is
compared through `Int64` so a negative count can never match a length. -/
@[leanto] def frameValid (count checksum : Int8) (payload : String) : Bool :=
  count.toInt64 == Int64.ofNat payload.length && byteChecksum payload == checksum

end Examples.Validators
