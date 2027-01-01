import Leanto
/-! Two fields that the languages' letters can't tell apart (tests/genout/taken-names.sh). -/
namespace Fixtures.SameLetters
structure P where
  xα : Nat
  xβ : Nat
@[leanto] def first (p : P) : Nat := p.xα
end Fixtures.SameLetters
