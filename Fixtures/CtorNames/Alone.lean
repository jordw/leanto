import Leanto

/-! `Outcome` of Fixtures/CtorNames.lean alone in its module: its
constructor classes have the same names here (`OutcomeRequested`,
`OutcomeRejected`), where no other type has a `rejected`. -/

namespace Fixtures.CtorNames.Alone

@[leanto] inductive Outcome where
  | requested (id : Nat)
  | rejected (reason : String)

@[leanto] def describe : Outcome → String
  | .requested id => s!"requested {id}"
  | .rejected reason => s!"rejected: {reason}"

end Fixtures.CtorNames.Alone
