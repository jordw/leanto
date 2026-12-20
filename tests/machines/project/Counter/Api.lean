import Leanto

/-! The fixture model: one exported function (the model convention's
folder shape: `Api.lean` is what makes `Counter/` a discovered model). -/

namespace Counter

/-- Twice the input. -/
@[leanto] def doubled (n : Nat) : Nat :=
  n + n

end Counter
