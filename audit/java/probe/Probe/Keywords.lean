import Leanto
/-! Java keywords and contextual keywords as Lean names. -/
namespace Probe.Keywords

@[leanto] structure Rec where
  new : Nat
  int : String
  var : Bool
  yield : Nat
  record : Nat
  switch : Nat
  assert : Nat
  «public» : Nat
  goto : Nat
  hashCode : Nat
  getClass : Nat
  toJson : Nat
  codec : Nat
  deriving BEq

@[leanto] inductive Kind where
  | «public» | «private» | static | enum | case | null | true_
  deriving BEq, Inhabited

@[leanto] inductive Node where
  | int (v : Nat)
  | var (n : String)
  | object (xs : List Node)
  | record (r : Rec)

@[leanto] def total (r : Rec) : Nat :=
  let var := r.new + r.yield
  let yield := var + r.record + r.switch + r.assert + r.«public» + r.goto + r.hashCode + r.getClass + r.toJson + r.codec
  yield + r.int.length + (if r.var then 1 else 0)

@[leanto] def kindName : Kind → String
  | .«public» => "public" | .«private» => "private" | .static => "static" | .enum => "enum"
  | .case => "case" | .null => "null" | .true_ => "true_"

@[leanto] def nodeSize : Node → Nat
  | .int v => v
  | .var n => n.length
  | .object xs => xs.length
  | .record r => total r

@[leanto] def new (int : Nat) (class_ : Nat) : Nat := int + class_

#eval total ⟨1, "ab", true, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11⟩
#eval kindName .null
#eval nodeSize (.record ⟨1, "ab", true, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11⟩)
#eval new 1 2

end Probe.Keywords
