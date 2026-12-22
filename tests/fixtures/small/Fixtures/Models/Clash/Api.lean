import tests.fixtures.small.Fixtures.Models.B.Api
/-! A function with the name that B's file is imported under, for TypeScript: gen refuses it
(tests/fixtures/small/Fixtures/Models/clash-check.sh). -/
namespace Small.Fixtures.Models.Clash

/-- Mentions B's type, and calls nothing of B. -/
@[leanto] def BMod (d : B.Decision) : Nat := d.amount + 1

end Small.Fixtures.Models.Clash
