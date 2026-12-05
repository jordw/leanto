import Proofs.Rounding
import Proofs.Account
import Leanto.Specs

/-! Proofs of `Specs/Billing.lean`: arithmetic in `Proofs/Rounding.lean`,
accounts in `Proofs/Account.lean`. `Billing.Spec.daysRoundTrip` is tested
only (`@[leanto_unproved]`). -/

/- `lake build` fails unless every spec in `Specs/` is proved (or marked
`@[leanto_unproved]`) and no theorem in `Proofs/` uses `sorryAx` or a
non-standard axiom. -/
#leanto_check_specs Specs Proofs
