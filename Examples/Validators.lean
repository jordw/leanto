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

/-- `luhnSum` as a loop: `sum` is the sum so far. -/
def luhnSumGo (sum : Nat) : List Nat → Bool → Nat
  | [], _ => sum
  | d :: ds, double => luhnSumGo (sum + (if double then luhnDouble d else d)) ds (!double)
def luhnSumLoop (ds : List Nat) (double : Bool) : Nat := luhnSumGo 0 ds double
theorem luhnSumGo_eq (ds : List Nat) : ∀ sum double, luhnSumGo sum ds double = sum + luhnSum ds double := by
  induction ds with
  | nil => simp [luhnSumGo, luhnSum]
  | cons d ds ih => intro sum double; simp only [luhnSumGo, luhnSum, ih]; omega
@[csimp] theorem luhnSum_eq_loop : @luhnSum = @luhnSumLoop := by
  funext ds double; simp [luhnSumLoop, luhnSumGo_eq]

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

`parseI8`/`parseI16`/`parseI32` read a signed decimal field and reject a
value that does not fit the width: a wire validator never lets a length or
an offset wrap silently. `wireCount` and `byteChecksum` are the bytes a
frame's header carries, which do wrap. Every value is an ordinary integer;
the widths are ranges that the functions check.
-/

/-- `v` fits 8 bits: `-128..127`. -/
@[leanto] def fitsI8 (v : Int) : Bool := 0 ≤ v + 128 && v ≤ 127

/-- `v` fits 16 bits. -/
@[leanto] def fitsI16 (v : Int) : Bool := 0 ≤ v + 32768 && v ≤ 32767

/-- `v` fits 32 bits. -/
@[leanto] def fitsI32 (v : Int) : Bool := 0 ≤ v + 2147483648 && v ≤ 2147483647

/-- The number that decimal digits spell after `n`; `none` on another character. -/
@[leanto] def digitsFrom (n : Nat) : List Char → Option Nat
  | [] => some n
  | c :: cs => if c.isDigit then digitsFrom (n * 10 + digitVal c) cs else none

/-- A 64-bit magnitude: decimal digits up to `2^63 - 1`. -/
@[leanto] def parseMagnitude (cs : List Char) : Option Int :=
  match digitsFrom 0 cs with
  | some n => if n ≤ 9223372036854775807 then some (n : Int) else none
  | none => none

/-- A signed decimal integer: an optional `-`, then digits. `none` on an
empty string, a lone `-`, another character, or a magnitude over
`2^63 - 1` (so `-2^63` is not read). -/
@[leanto] def parseInt64 (s : String) : Option Int :=
  match s.toList with
  | [] => none
  | '-' :: rest => if rest.isEmpty then none else (parseMagnitude rest).map (-·)
  | cs => parseMagnitude cs

/-- A signed decimal field of 8 bits, `none` when it does not fit. -/
@[leanto] def parseI8 (s : String) : Option Int :=
  (parseInt64 s).bind fun v => if fitsI8 v then some v else none

/-- A signed decimal field of 16 bits, `none` when it does not fit. -/
@[leanto] def parseI16 (s : String) : Option Int :=
  (parseInt64 s).bind fun v => if fitsI16 v then some v else none

/-- A signed decimal field of 32 bits, `none` when it does not fit. -/
@[leanto] def parseI32 (s : String) : Option Int :=
  (parseInt64 s).bind fun v => if fitsI32 v then some v else none

/-- `n` as a signed byte, `-128..127`: it wraps, so 255 is -1. -/
@[leanto] def signedByte (n : Int) : Int := (n + 128) % 256 - 128

/-- The length of `payload` as a frame's header carries it, a signed byte. -/
@[leanto] def wireCount (payload : String) : Int := signedByte payload.length

/-- The sum of a payload's digits, as a signed byte. -/
@[leanto] def byteChecksum (payload : String) : Int :=
  signedByte (payload.toList.foldl (fun sum c => sum + digitVal c) 0 : Nat)

/-- A frame is valid when `count` is the payload's length and `checksum` its
`byteChecksum`. A count that wrapped is negative, so it never matches. -/
@[leanto] def frameValid (count checksum : Int) (payload : String) : Bool :=
  fitsI8 count && count == payload.length && byteChecksum payload == checksum

end Examples.Validators
