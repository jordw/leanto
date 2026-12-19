import Leanto
/-! Legacy's public API: kept for host compatibility, specified loosely. -/
namespace App.Legacy

/-- The legacy score of a count. -/
@[leanto] def legacyScore (n : Nat) : Nat :=
  n * 2 + 1

end App.Legacy
