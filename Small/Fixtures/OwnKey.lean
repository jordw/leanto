import Leanto
/-! A type of your own called `Key`, with `open Leanto`: the class `Leanto.Key` is protected, so the name is yours. -/
namespace Small.Fixtures.OwnKey
structure Key where
  id : Nat
end Small.Fixtures.OwnKey
open Leanto Small.Fixtures.OwnKey
def Small.Fixtures.OwnKey.next (k : Key) : Key := ⟨k.id + 1⟩
