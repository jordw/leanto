import Examples.Validators

/-!
# Spec: Luhn and IBAN check digits

Luhn: appending `luhnCheckDigit s` to any digit string `s` gives a valid
number, and changing any one character of a valid number makes it invalid
(the classic guarantee: every single-digit typo is caught). IBAN: a country
code, the check digits `ibanCheckDigits` computes and a BBAN make a valid
IBAN, under the format's own assumptions on the parts (stated below).
-/

namespace Examples.Validators.Spec
open Examples.Validators

/-- Appending the check digit to a string of digits (possibly empty) makes it Luhn-valid. -/
def luhnCheckDigitValid : Prop := ∀ s : String,
  (∀ c ∈ s.toList, c.isDigit = true) → luhnValid (s.push (luhnCheckDigit s)) = true

/-- Luhn detects every single-character substitution: if `s` is valid, changing one of
its characters to anything else gives an invalid string. -/
def luhnDetectsSubstitution : Prop := ∀ (pre post : List Char) (a b : Char), a ≠ b →
  luhnValid (String.ofList (pre ++ a :: post)) = true →
  luhnValid (String.ofList (pre ++ b :: post)) = false

/-- A country code (two upper-case letters), its check digits and a BBAN (1 to 30 digits
and upper-case letters) form a valid IBAN. -/
def ibanCheckDigitsValid : Prop := ∀ (c1 c2 : Char) (bban : String),
  c1.isUpper = true → c2.isUpper = true →
  bban.toList ≠ [] → bban.length ≤ 30 → (∀ c ∈ bban.toList, c.isDigit = true ∨ c.isUpper = true) →
  ibanValid (String.ofList [c1, c2] ++ ibanCheckDigits (String.ofList [c1, c2]) bban ++ bban) = true

end Examples.Validators.Spec
