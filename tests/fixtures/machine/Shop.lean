import Leanto
/-! The types of the guide's table of values ("Call the generated code"), each taken by a function that says what it got
(tests/genout/call-examples.sh). -/
namespace Shop
structure Line where
  name : String
  cents : Nat
inductive Pay where
  | cash
  | card (last4 : String)
inductive Size where
  | small
  | large
@[leanto] def nat (x : Nat) : String := toString x
@[leanto] def int (x : Int) : String := if x < 0 then "-" ++ toString x.natAbs else toString x.natAbs
@[leanto] def bool (x : Bool) : String := if x then "yes" else "no"
@[leanto] def string (x : String) : String := x ++ "."
@[leanto] def list (x : List Nat) : String := x.foldl (fun s n => s ++ toString n ++ ";") ""
@[leanto] def option (x : Option Nat) : String := match x with | none => "none" | some n => toString n
@[leanto] def pair (x : Nat × String) : String := toString x.1 ++ x.2
@[leanto] def line (x : Line) : String := x.name ++ toString x.cents
@[leanto] def pay (x : Pay) : String := match x with | .cash => "cash" | .card d => "card " ++ d
@[leanto] def size (x : Size) : String := match x with | .small => "small" | .large => "large"
@[leanto] def outcome (x : Except String Nat) : String := match x with | .error e => "error " ++ e | .ok n => toString n
end Shop
