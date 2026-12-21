import tests.fixtures.small.Fixtures.Models.Owner.Api
/-! Model Stray mentions Owner's `Stray`, which no exported function of Owner
mentions: refused (Owner's generated file does not carry it). -/
namespace Small.Fixtures.Models.Stray

/-- Refused: `Owner.Stray` is in no generated file. -/
@[leanto] def size (s : Owner.Stray) : Nat := s.n

end Small.Fixtures.Models.Stray
