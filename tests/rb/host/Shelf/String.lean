import Leanto
-- A Lean module whose last component is a Ruby core class (`String`)
namespace Shelf.String

@[leanto] def build (n : Nat) : String := Id.run do
  let mut s := ""
  for i in [0:n] do s := s.push (Char.ofNat (97 + i % 26))
  return s

@[leanto] def reps (n : Nat) : List Nat := List.replicate n 7

end Shelf.String
