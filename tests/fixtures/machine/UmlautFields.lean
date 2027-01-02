import Leanto
namespace Machine.UmlautFields
structure Box where
  größe : Nat
  «naïve» : String
@[leanto] def messen (b : Box) (é : Nat) : Nat := b.größe + é + b.«naïve».length
@[leanto] def änder (b : Box) : Box := { b with größe := b.größe + 1 }
end Machine.UmlautFields
