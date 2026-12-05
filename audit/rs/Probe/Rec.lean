import Leanto
namespace Probe.Rec

@[leanto] inductive Node where
  | mk (v : Nat) (next : Option Node)

@[leanto] def nodeLen : Node → Nat
  | .mk _ none => 1
  | .mk _ (some n) => 1 + nodeLen n

@[leanto] inductive PT where
  | leaf (n : Nat)
  | pair (p : PT × PT)

@[leanto] def ptSum : PT → Nat
  | .leaf n => n
  | .pair (a, b) => ptSum a + ptSum b

@[leanto] inductive ET where
  | leaf
  | wrap (e : Except String ET)

@[leanto] def etDepth : ET → Nat
  | .leaf => 0
  | .wrap (.error _) => 1
  | .wrap (.ok e) => 1 + etDepth e

mutual
@[leanto] inductive A where
  | stop
  | toB (b : B)
@[leanto] inductive B where
  | toA (n : Nat) (a : A)
end

mutual
@[leanto] def aLen : A → Nat
  | .stop => 0
  | .toB b => 1 + bLen b
@[leanto] def bLen : B → Nat
  | .toA n a => n + aLen a
end

@[leanto] structure Tree where
  label : String
  kids : List Tree

@[leanto] def treeSize : Tree → Nat
  | ⟨_, kids⟩ => 1 + (kids.attach.map fun ⟨k, _⟩ => treeSize k).foldl (· + ·) 0

@[leanto] def report : List String :=
  [toString (nodeLen (.mk 1 (some (.mk 2 none)))), toString (ptSum (.pair (.leaf 1, .pair (.leaf 2, .leaf 3)))),
   toString (etDepth (.wrap (.ok (.wrap (.error "x"))))), toString (aLen (.toB (.toA 5 (.toB (.toA 2 .stop))))),
   toString (treeSize ⟨"r", [⟨"a", []⟩, ⟨"b", [⟨"c", []⟩]⟩]⟩)]

end Probe.Rec
