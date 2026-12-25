import Leanto
/-! Types whose parameter no field has a value of, at types of the user's own that nothing else mentions
(tests/genout/unused-parameter.sh). -/
namespace Fixtures.UnusedParameter
structure Pt where
  x : Nat
inductive Color where
  | red
  | blue
inductive Shape where
  | dot (at_ : Pt)
  | line (from_ to : Pt)
/-- An identifier that says what it is of. -/
structure Id (α : Type) where
  n : Nat
inductive T (α : Type) where
  | node (kids : List (T α))
  | leaf
structure Both where
  a : Id Shape
  b : Id (List Color)
@[leanto] def next (i : Id Pt) : Id Pt := ⟨i.n + 1⟩
@[leanto] def same (t : T Pt) : T Pt := t
@[leanto] def size (t : T Color) : Nat := match t with
  | .leaf => 1
  | .node kids => kids.length
@[leanto] def swap (b : Both) : Both := { b with a := ⟨b.a.n + b.b.n⟩ }
@[leanto] def options (i : Id (Option Pt)) : Nat := i.n
@[leanto] def arrays (i : Id (Array Pt)) (j : Id (Array Nat)) : Nat := i.n + j.n
structure Bag where
  xs : List Nat
@[leanto] def bags (i : Id Bag) (j : Id (List Nat)) : Id Bag := ⟨i.n + j.n⟩
end Fixtures.UnusedParameter
