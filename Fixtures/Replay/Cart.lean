import Fixtures.Replay
import Examples.Cart

/-! Cases of `Examples.Cart`, replayed in every language (`Fixtures.Replay`).
What host code sees of its types (`Tier`, `LineItem`) stays in
tests/<lang>/examples*. -/

namespace Fixtures.Replay.Cart

open Fixtures.Replay Examples.Cart

@[leanto] def cases : List Case := [
  case% subtotal [⟨"a", 250, 2⟩, ⟨"b", 99, 3⟩], case% subtotal [],
  -- no overflow or float rounding: values beyond 2^53 and 2^64
  case% subtotal [⟨"x", 2 ^ 60, 3⟩], case% subtotal [⟨"x", 2 ^ 60, 30⟩], case% subtotal [⟨"x", 2 ^ 64, 3⟩],
  case% subtotal [⟨"x", 2 ^ 70, 3⟩],
  case% tierPct .basic, case% tierPct .silver, case% tierPct .gold
]

end Fixtures.Replay.Cart
