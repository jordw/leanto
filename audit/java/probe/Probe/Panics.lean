import Leanto

namespace Probe.Panics

@[leanto] structure Pt where
  x : Nat
  y : String
  deriving Inhabited, Repr

@[leanto] def getPt (xs : List Pt) (i : Nat) : Pt := xs[i]!
@[leanto] def getArr (xs : Array Pt) (i : Nat) : Pt := xs[i]!
@[leanto] def headOf (xs : List Nat) : Nat := xs.head!
@[leanto] def optGet (o : Option String) : String := o.get!
@[leanto] def boom (n : Nat) : Pt := if n > 3 then panic! "too big" else ⟨n, "ok"⟩
@[leanto] def setBang (xs : Array Nat) (i : Nat) : List Nat := (xs.set! i 9).toList
@[leanto] def exceptChain (a b : Nat) : Except String Nat := do
  let x ← (if a == 0 then throw "a is zero" else pure (100 / a) : Except String Nat)
  let y ← (if b == 0 then throw "b is zero" else pure (x / b) : Except String Nat)
  return x + y
@[leanto] def exceptCatch (a : Nat) : Except String Nat :=
  tryCatch (if a == 0 then throw "zero" else pure a) (fun e => pure e.length)
@[leanto] def nested (o : Option (Option (Option Nat))) : Nat :=
  match o with
  | none => 0
  | some none => 1
  | some (some none) => 2
  | some (some (some n)) => 3 + n

#eval (getPt [] 3).x
#eval (getArr #[] 3).y
#eval headOf []
#eval optGet none
#eval (boom 5).x
#eval setBang #[1, 2] 5
#eval exceptChain 5 0
#eval exceptChain 5 2
#eval exceptCatch 0
#eval [nested none, nested (some none), nested (some (some none)), nested (some (some (some 4)))]

end Probe.Panics
