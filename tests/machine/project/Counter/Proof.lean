import Counter.Spec

namespace Counter

theorem doubled_ge : Spec.doubled_ge := by
  intro n
  simp only [doubled]
  omega

end Counter
