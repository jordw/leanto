import Leanto
/-! Java keywords and contextual keywords as Lean names. -/
namespace Probe.KeywordsCodec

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
  CODEC : Nat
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
  let yield := var + r.record + r.switch + r.assert + r.«public» + r.goto + r.hashCode + r.getClass + r.toJson + r.CODEC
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


end Probe.KeywordsCodec
