/-!
# Two facts about the NaN of Lean's `Float` model, for the float links of Java, Go and Rust

The generated programs canonicalise a NaN result to the quiet NaN `0x7ff8000000000000` (Java's
`doubleToLongBits`, Go's and Rust's `canon`), and negate a NaN with the sign bit flipped. The links
state their results up to the NaN's identity (`FDen`: the same float, or both NaNs); that needs
exactly these two facts. `Float` is a model (`Float.isNaN` is `toModel.isNaN`, `Float.neg` is
`-toModel`), so both are theorems, not assumptions.
-/

namespace Correctness.EndToEnd

/-- The canonical quiet NaN is a NaN. -/
theorem canonNaN_isNaN : (Float.ofBits 0x7ff8000000000000).isNaN = true := by rfl

/-- Negating a NaN gives a NaN: the model's `neg` unpacks, flips the sign of a `notANumber`
(which has none) and packs it again. -/
theorem float_neg_isNaN (x : Float) (h : x.isNaN = true) : (Float.neg x).isNaN = true := by
  obtain ⟨m⟩ := x
  have hu : m.unpack = .notANumber := by
    have h : m.unpack.isNaN = true := h
    revert h; cases hm : m.unpack <;> simp [Float.Model.UnpackedFloat.isNaN]
  show (Float.Model.neg m).unpack.isNaN = true
  rw [show Float.Model.neg m = Float.Model.pack m.unpack.neg from rfl, hu]
  rfl

/-- info: 'Correctness.EndToEnd.canonNaN_isNaN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonNaN_isNaN

/-- info: 'Correctness.EndToEnd.float_neg_isNaN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms float_neg_isNaN

end Correctness.EndToEnd
