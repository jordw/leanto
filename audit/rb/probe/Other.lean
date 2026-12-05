import Leanto
namespace Other

@[leanto] def parse (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"not a number: {s}"

@[leanto] def isOk (e : Except String Nat) : Bool :=
  match e with
  | .ok _ => true
  | .error _ => false

@[leanto] def firstWord (s : String) : String := (s.splitOn " ").headD ""
@[leanto] def deep (n : Nat) : Option (Option Nat) := if n == 0 then some none else some (some n)

end Other
