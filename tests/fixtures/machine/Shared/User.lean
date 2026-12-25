import tests.fixtures.machine.Shared.Base
/-! Takes the type of Base.lean. -/
@[leanto] def readEntry (e : Domain.Entry) : Nat := entryId e + 1
@[leanto] def passEntry (e : Domain.Entry) : Domain.Entry := e
