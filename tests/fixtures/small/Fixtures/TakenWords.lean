import Leanto
/-! Arguments, variables and fields called as a word that one of the languages keeps for itself: each language that can't have it as a
variable's name has another there, and TypeScript refused them. -/
namespace Small.Fixtures.TakenWords
structure Parcel where
  package : Nat
  «public» : String
@[leanto] def send (package : Nat) («await» : Nat) (delete : Bool) : Nat :=
  let void := package * 2 + «await»
  if delete then void else void + 1
@[leanto] def open_ (p : Parcel) (arguments : List Nat) : Nat := arguments.foldl (fun static eval => static + eval * p.package) p.public.length
@[leanto] def pick (yield : Option Nat) (rt Math : Nat) : Nat := match yield with | some super => super + rt | none => Math
@[leanto] def report (n : Nat) : String :=
  s!"{send n 3 (n % 2 == 0)} {open_ ⟨n, "ab"⟩ [1, n, 3]} {pick (if n % 3 == 0 then none else some n) 4 (n + 9)}"
end Small.Fixtures.TakenWords
