import Probe.Common
/-! Partial application of function values, identifier collisions,
reserved words. -/
namespace Probe.Misc
open Probe

-- partial application of a function-typed parameter
@[leanto] def filterBy (f : Nat → Nat → Bool) (k : Nat) (xs : List Nat) : List Nat := xs.filter (f k)
@[leanto] def useFilterBy (k : Nat) (xs : List Nat) : List Nat := filterBy (fun a b => a < b) k xs
@[leanto] def mapBy (g : Nat → Nat → Nat) (xs : List Nat) : List Nat := xs.map (g 10)
@[leanto] def useMapBy (xs : List Nat) : List Nat := mapBy (fun a b => a - b) xs
@[leanto] def anyBy (r : Nat → Nat → Bool) (xs ys : List Nat) : List Nat := xs.filter (fun x => ys.any (r x))
@[leanto] def useAnyBy (xs ys : List Nat) : List Nat := anyBy (· == ·) xs ys
@[leanto] def eraseDupsNat (xs : List Nat) : List Nat := xs.eraseDups
@[leanto] def compose (xs : List Nat) : List Nat :=
  let add := fun (a b : Nat) => a + b
  let fs := [add 1, add 2]
  fs.map (fun f => f 5) ++ xs.map (add 3)
@[leanto] def curried (a : Nat) : Nat → Nat → Nat := fun b c => a * 100 + b * 10 + c
@[leanto] def useCurried (xs : List Nat) : List Nat := xs.map (curried 1 2)

-- identifier collisions
@[leanto] def rt (n : Nat) : Nat := n + 1
@[leanto] def useRt (n : Nat) : Nat := rt n - 3
@[leanto] def Number (n : Nat) : Nat := n * 2
@[leanto] def BigInt (n : Nat) : Nat := n * 3
@[leanto] def String (n : Nat) : Nat := n * 5
@[leanto] def useGlobals (n : Nat) (xs : List Nat) : _root_.String := toString (Number n + BigInt n + String n + xs.length) ++ toString (xs[2]?.getD 0)
@[leanto] def Foo.bar (n : Nat) : Nat := n + 100
@[leanto] def Foo_bar (n : Nat) : Nat := n + 200
@[leanto] def useFoo (n : Nat) : Nat := Foo.bar n * 1000 + Foo_bar n
@[leanto] def f₁ (n : Nat) : Nat := n + 1
@[leanto] def f₂ (n : Nat) : Nat := n + 2
@[leanto] def useF (n : Nat) : Nat := f₁ n * 1000 + f₂ n

@[leanto] inductive Tagged where
  | t (tag : Nat) (other : Nat)
  | u (constructor : Nat) (toString : Nat) (__proto__ : Nat) (hasOwnProperty : Nat)
  deriving Leanto.EncodeJson, BEq
@[leanto] structure Weird where
  constructor : Nat
  __proto__ : Nat
  valueOf : Nat
  deriving Leanto.EncodeJson, BEq
@[leanto] def mkTagged (n : Nat) : Tagged := if n == 0 then .t 1 2 else .u n (n + 1) (n + 2) (n + 3)
@[leanto] def tagSum (t : Tagged) : Nat := match t with | .t a b => a * 10 + b | .u a b c d => a + b + c + d
@[leanto] def mkWeird (n : Nat) : Weird := ⟨n, n + 1, n + 2⟩
@[leanto] def weirdSum (w : Weird) : Nat := w.constructor + w.__proto__ * 10 + w.valueOf * 100
@[leanto] def weirdRoundTrip (n : Nat) : Nat := weirdSum (mkWeird n)

-- locals named like JS globals and keywords
@[leanto] def locals (undefined NaN Infinity Object Symbol Math «this» «self» x' x₁ x₂ : Nat) : Nat :=
  let «arguments» := undefined + NaN
  let «eval» := Infinity * Object
  «arguments» + «eval» + Symbol + Math + «this» + «self» + x' + x₁ * 10 + x₂ * 100


def cases : List _root_.String :=
  [0, 3, 7].flatMap (fun k => [case "useFilterBy" [j k, j [1, 5, 9, 2]] (useFilterBy k [1, 5, 9, 2])]) ++
  [case "useMapBy" [j [1, 5, 20]] (useMapBy [1, 5, 20]), case "useAnyBy" [j [1, 2, 3], j [2, 3, 4]] (useAnyBy [1, 2, 3] [2, 3, 4]),
   case "eraseDupsNat" [j [1, 2, 1, 3, 2]] (eraseDupsNat [1, 2, 1, 3, 2]), case "compose" [j [1, 2]] (compose [1, 2]),
   case "useCurried" [j [3, 4]] (useCurried [3, 4]),
   case "useRt" [j 10] (useRt 10), case "useGlobals" [j 4, j [7, 8, 9]] (useGlobals 4 [7, 8, 9]),
   case "useFoo" [j 1] (useFoo 1), case "useF" [j 1] (useF 1),
   case "mkTagged" [j 0] (mkTagged 0), case "mkTagged" [j 5] (mkTagged 5), case "tagSum" [j (mkTagged 0)] (tagSum (mkTagged 0)),
   case "tagSum" [j (mkTagged 5)] (tagSum (mkTagged 5)), case "mkWeird" [j 1] (mkWeird 1), case "weirdSum" [j (mkWeird 1)] (weirdSum (mkWeird 1)),
   case "weirdRoundTrip" [j 1] (weirdRoundTrip 1),
   case "locals" ((List.range 11).map j) (locals 0 1 2 3 4 5 6 7 8 9 10)]

#eval emit "Misc" cases
end Probe.Misc
