import Examples.Money

/-!
# Spec: formatting and parsing money

`format` writes cents as `"-$1,234.56"`; `parse` reads strings back into
cents. The main spec says exactly which strings `parse` accepts and what it
returns for them: the output of `format x`, and the same with the thousands
separators left out, each giving `x`. Nothing else. The other three follow
from it, stated separately because they are what callers rely on. No
assumptions: every `Int` and every `String`.
-/

namespace Examples.Money.Spec
open Examples.Money

/-- `parse` accepts exactly `format x` and `format x` without its `,`s, and returns `x`. -/
def parseExact : Prop := ∀ (s : String) (x : Int),
  parse s = some x ↔ (s = format x ∨ s.toList = (format x).toList.filter (· != ','))

/-- Round trip: every amount reads back as itself. -/
def roundTrip : Prop := ∀ x : Int, parse (format x) = some x

/-- A string without a decimal digit is rejected. -/
def rejectsNoDigits : Prop := ∀ s : String, (∀ c ∈ s.toList, c.isDigit = false) → parse s = none

/-- A string with a `,` is accepted only if it is exactly what `format` writes: separators
anywhere else (`"$12,34.56"`, `"$1,234,.00"`, `"$0,123.00"`) are rejected. -/
def separatorsExact : Prop := ∀ (s : String) (x : Int), ',' ∈ s.toList → parse s = some x → s = format x

end Examples.Money.Spec
