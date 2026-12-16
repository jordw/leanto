import Leanto.IR.EvalPrim

/-!
# The evaluator's maps are Lean's maps

A map value of the evaluator is a `Std.HashMap.Raw` (`Val.map`: a value may not
hold the well-formedness proof). Its `alter` and `modify` are `rawAlter` and
`rawModify` (Leanto/IR/EvalPrim.lean), the `Raw₀` functions `Std.HashMap.alter`
and `Std.HashMap.modify` run: on the `Raw` of a `Std.HashMap` they are those
functions, so the evaluator's `alter`/`modify` add no behavior of their own.
-/

namespace Correctness.Eval.RawMap

open Leanto.IR Leanto.IR.Eval

/-- A `Std.HashMap` as the evaluator holds it. -/
def raw (m : Std.HashMap Key Val) : Std.HashMap.Raw Key Val := ⟨m.inner.inner⟩

theorem rawAlter_eq (m : Std.HashMap Key Val) (a : Key) (f : Option Val → Option Val) :
    rawAlter (raw m) a f = raw (m.alter a f) := by
  unfold rawAlter raw
  split
  · rfl
  · exact absurd m.inner.wf.size_buckets_pos ‹_›

theorem rawModify_eq (m : Std.HashMap Key Val) (a : Key) (f : Val → Val) :
    rawModify (raw m) a f = raw (m.modify a f) := by
  unfold rawModify raw
  split
  · rfl
  · exact absurd m.inner.wf.size_buckets_pos ‹_›

#print axioms rawAlter_eq
#print axioms rawModify_eq

end Correctness.Eval.RawMap
