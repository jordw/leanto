import Leanto
import Shelf.String
namespace Shelf.Consts

-- types named like the runtime's module and the library's root module:
-- generated code must name `::Leanto::Rt` and `::Shelf::String` absolutely
@[leanto] structure Leanto where
  n : Nat
@[leanto] structure Shelf where
  v : Nat

deriving instance _root_.Leanto.EncodeJson for Leanto

@[leanto] def useBoth (a : Leanto) (b : Shelf) : Nat := a.n - b.v

@[leanto] def strBuild (n : Nat) : String := Id.run do
  let mut s := ""
  for i in [0:n] do s := s ++ toString i
  return s

@[leanto] def maybe (n : Nat) : Except String (Option (Option Nat)) :=
  if n == 0 then .error "zero" else .ok (some none)

-- a call into the sibling module `Shelf.String`
@[leanto] def letters (n : Nat) : String := Shelf.String.build n

end Shelf.Consts
