import Leanto.IR.EvalPrim

/-!
# Map keys that normalizing leaves alone

The evaluator reads a map key in the map's key form (`mapKeyIn`): when the map
or the key holds a fixed-width or signed number (`keySample?`), literal keys
are converted to that width. A key with no such number in it is already in
its form, whatever the map's keys are, as long as they have none either:
then `mapKeyIn` returns the map and the key unchanged (`mapKeyIn_eq_self`).

The key types `Examples/` uses (`Nat`, `String`, pairs of them, and
structures and enums whose fields are of these types) are of this kind
(`keySample?_nat`, ...). For `Int`, `UIntN` and `IntN` keys, and anything
holding one, normalizing is not shown to do nothing: that a key argument
already has its map's width is a typing fact the evaluator does not keep.
-/

namespace Correctness.Eval.MapsOk

open Leanto.IR Leanto.IR.Eval

@[simp] theorem keySample?_nat (n : Nat) : keySample? (.nat n) = false := by simp [keySample?]
@[simp] theorem keySample?_str (s : String) : keySample? (.str s) = false := by simp [keySample?]
@[simp] theorem keySample?_char (c : Char) : keySample? (.char c) = false := by simp [keySample?]
@[simp] theorem keySample?_bool (b : Bool) : keySample? (.bool b) = false := by simp [keySample?]
@[simp] theorem keySample?_prod (a b : Key) :
    keySample? (.prod a b) = (keySample? a || keySample? b) := by simp [keySample?]

theorem keySampleFields_eq (fs : List (String × Key)) :
    keySampleFields fs = fs.any (fun f => keySample? f.2) := by
  induction fs with
  | nil => simp [keySampleFields]
  | cons f fs ih => simp [keySampleFields, ih]

@[simp] theorem keySample?_obj (ty : Lean.Name) (c : String) (idx : Nat) (fs : List (String × Key)) :
    keySample? (.obj ty c idx fs) = fs.any (fun f => keySample? f.2) := by
  rw [keySample?, keySampleFields_eq]

/-- With no fixed-width or signed number in the map's keys or in `k`,
normalizing does nothing. -/
theorem mapKeyIn_eq_self {m : Std.HashMap.Raw Key Val} {k : Key}
    (hm : ∀ s ∈ m.keys, keySample? s = false) (hk : keySample? k = false) :
    mapKeyIn m k = (m, k) := by
  have hf : m.keys.find? keySample? = none := by
    rw [List.find?_eq_none]
    intro s hs
    simp [hm s hs]
  simp [mapKeyIn, hf, hk]

#print axioms mapKeyIn_eq_self

end Correctness.Eval.MapsOk
