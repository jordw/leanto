import Counter.Api

/-! The fixture model's spec. -/

namespace Counter.Spec

/-- `doubled` never shrinks its input. -/
def doubled_ge : Prop := ∀ n, n ≤ doubled n

end Counter.Spec
