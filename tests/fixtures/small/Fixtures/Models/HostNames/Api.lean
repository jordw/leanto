import Leanto
/-! Types with the names of the hosts' own, each with a list, so that each is there in two forms (tests/genout/host-names.sh). -/
namespace Small.Fixtures.Models.HostNames
structure Box where
  ids : List Nat
structure Integer where
  ids : List Nat
structure Final where
  ids : List Nat
structure Order where
  id : Nat
inductive Kind where
  | small (n : Nat)
  | large (n : Nat)
@[leanto] def number (o : Order) : Nat := o.id
@[leanto] def size (k : Kind) : Nat := match k with
  | .small n => n
  | .large n => n + 100
@[leanto] def boxed (b : Box) : Nat := b.ids.length
@[leanto] def whole (i : Integer) : Nat := i.ids.length
@[leanto] def last (f : Final) : Nat := f.ids.length
end Small.Fixtures.Models.HostNames
