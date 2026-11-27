import Leanto

/-! Library coverage: native mappings and library functions translated from
their Lean definitions. -/

namespace Examples.Lib

@[leanto] structure Order where
  id : String
  cents : Nat
  paid : Bool

/-- Native: `filter`, `map`, `any`, `all`, `isEmpty`. -/
@[leanto] def unpaidTotal (os : List Order) : Nat :=
  (os.filter (fun o => !o.paid)).foldl (fun acc o => acc + o.cents) 0

@[leanto] def allPaid (os : List Order) : Bool := !os.isEmpty && os.all (·.paid)

/-- Native `find?` with `Option` handling. -/
@[leanto] def centsOf (os : List Order) (id : String) : Nat :=
  match os.find? (fun o => o.id == id) with
  | some o => o.cents
  | none => 0

@[leanto] def firstId (os : List Order) : String :=
  (os.head?.map (·.id)).getD "none"

/-- Translated from Lean's definitions: `Option.bind`, `List.getLast?`,
`List.zipWith`, `List.partition`. -/
@[leanto] def lastCents (os : List Order) : Option Nat :=
  os.getLast?.bind (fun o => if o.paid then some o.cents else none)

@[leanto] def pairSums (xs ys : List Nat) : List Nat := List.zipWith (· + ·) xs ys

@[leanto] def split (os : List Order) : List Order × List Order := os.partition (·.paid)

@[leanto] def label (n : Nat) : String := "#" ++ toString n

@[leanto] def twice (n : Nat) : Nat := 2 * n

/-- Point-free use of a user function (partial application). -/
@[leanto] def doubled (xs : List Nat) : List Nat := xs.map twice

/-- A definition whose body is a lambda, applied to all its arguments. -/
@[leanto] def adder (k : Nat) : Nat → Nat := fun x => x + k
@[leanto] def addOneTo (xs : List Nat) : List Nat := xs.map (adder 1)
@[leanto] def three : Nat := adder 1 2

end Examples.Lib
