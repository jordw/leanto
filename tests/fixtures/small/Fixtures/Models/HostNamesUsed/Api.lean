import tests.fixtures.small.Fixtures.Models.HostNames.Api
/-! Another model with those types in its own, in fields that are called as they are. -/
namespace Small.Fixtures.Models.HostNamesUsed
structure All where
  box : HostNames.Box
  integer : HostNames.Integer
  final : HostNames.Final
@[leanto] def all (n : Nat) : All := ⟨⟨List.range n⟩, ⟨[n]⟩, ⟨[n, n]⟩⟩
@[leanto] def count (a : All) : Nat := HostNames.boxed a.box * 100 + HostNames.whole a.integer * 10 + HostNames.last a.final
structure Line where
  order : HostNames.Order
  Kind : HostNames.Kind
@[leanto] def worth (l : Line) : Nat := match l.Kind with
  | .small n => n + l.order.id
  | .large _ => HostNames.size l.Kind * HostNames.number l.order
@[leanto] def line (n : Nat) : Line := ⟨⟨n⟩, if n % 2 = 0 then .small n else .large n⟩
@[leanto] def moved (l : Line) : Line := { l with order := ⟨l.order.id + 1⟩ }
@[leanto] def sum (n : Nat) : Nat := count (all n) + worth (moved (line n)) + worth (line (n + 1))
end Small.Fixtures.Models.HostNamesUsed
