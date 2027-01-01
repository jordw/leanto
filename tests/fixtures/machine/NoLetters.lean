import Leanto
/-! A function whose name has no letter that the languages can have (tests/genout/taken-names.sh). -/
namespace Fixtures.NoLetters
@[leanto] def «α» (n : Nat) : Nat := n + 1
@[leanto] def «β» (n : Nat) : Nat := n + 2
end Fixtures.NoLetters
