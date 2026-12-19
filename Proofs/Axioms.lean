import Lean
import Proofs.Paxos
import Proofs.Raft
import Proofs.RaftKit
import Proofs.FeatureFlags
import Proofs.Money
import Proofs.Validators
import Proofs.Semver
import Proofs.ORSet
import Proofs.PaxosStable
import Leanto.ImplProofs
import Proofs.Consent
import Proofs.MoneyArith
import Proofs.ValidatorsWire
import Proofs.RaftTransitions
import Proofs.PaxosTransitions
import Proofs.Cart

import Leanto.Specs

/-!
# Axiom check

`lake build` fails unless every `Spec.*` in `Specs/` has a proof (or is
marked `@[leanto_unproved]`) and no proof, nor any theorem in `Proofs/`,
depends on `sorryAx` or on an axiom beyond Lean's standard three
(`Leanto.Specs`; `leanto check Specs proposals Proofs` reports the same in
detail). The same holds for the proposed specs in `proposals/`.
A new spec or proof file must be imported above.
-/

#leanto_check_specs Specs Proofs
#leanto_check_specs proposals Proofs
