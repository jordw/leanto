import Lean
import Proofs.Paxos
import Proofs.Raft
import Proofs.RaftKit
import Proofs.FeatureFlags
import Proofs.Money
import Proofs.Validators
import Proofs.Semver
import Proofs.ORSet

import Leanto.Specs

/-!
# Axiom check

`lake build` fails unless every `Spec.*` in `Specs/` has a proof (or is
marked `@[leanto_unproved]`) and no proof, nor any theorem in `Proofs/`,
depends on `sorryAx` or on an axiom beyond Lean's standard three
(`Leanto.Specs`; `leanto check Specs Proofs` reports the same in detail).
A new spec or proof file must be imported above.
-/

#leanto_check_specs Specs Proofs
