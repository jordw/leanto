import tests.fixtures.small.FileMutantsTS
/-! A TypeScript file with one thing changed is refused (tests/fixtures/small/FileMutantsTS.lean). -/

/-- info: accepted: -/
#guard_msgs in
#file_mutants Examples.Cart.subtotal Examples.Cart.tierPct
/-- info: accepted: -/
#guard_msgs in
#file_mutants Examples.Consent.decideConsent Examples.Consent.stepPhase
/-- info: accepted: -/
#guard_msgs in
#file_mutants Small.Fixtures.CallbacksOrder.foldrOrder Small.Fixtures.CallbacksOrder.recList Small.Fixtures.CallbacksOrder.matchOrder
/-- info: accepted: -/
#guard_msgs in
#file_mutants Small.Fixtures.CallbacksOrder.andOrder Small.Fixtures.CallbacksOrder.argOrder Small.Fixtures.CallbacksOrder.letOrder
/-- info: accepted: -/
#guard_msgs in
#file_mutants Small.Fixtures.OptionalFields.text
/-- info: accepted: -/
#guard_msgs in
#file_mutants Examples.Money.format Examples.Money.parse Examples.Money.convertCents Examples.Money.splitCharge
/-- info: accepted: -/
#guard_msgs in
#file_mutants Examples.Validators.ibanValid Examples.Validators.luhnValid Examples.Validators.parseInt64 Examples.Validators.frameValid
