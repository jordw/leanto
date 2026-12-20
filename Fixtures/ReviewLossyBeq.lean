import Leanto

/-! Review finding: `leanto check` does not require `LawfulBEq`/lawful
`Hashable` on the state type (Leanto/Machine.lean `MachineAttr.mkEntry`
asks only for `BEq`, `Hashable`, `EncodeJson`).

`lossy`'s `BEq` and `Hashable` ignore the `bad` field, so the search takes
the two states `⟨1, false⟩` and `⟨1, true⟩` for one, and never reaches the
state that breaks `notBad`. The certificate re-check uses the same `BEq`, so
it agrees: the check says OK. `lossyTruth` is the same machine over a state
type with the derived (lawful) instances. The theorems of Machine.lean
(`invariant_of_certified`) need `LawfulBEq`, so no `native_decide` proof could
discharge `lossy.certified`, but `leanto check` reports OK all the same.
`tests/machine/review.sh` compares the two verdicts. -/

namespace Fixtures.ReviewLossyBeq

open Leanto

structure Lossy where
  n : Nat
  bad : Bool
  deriving Repr, Leanto.EncodeJson

instance : BEq Lossy := ⟨fun a b => a.n == b.n⟩
instance : Hashable Lossy := ⟨fun a => hash a.n⟩

structure Honest where
  n : Nat
  bad : Bool
  deriving Repr, BEq, Hashable, Leanto.EncodeJson

inductive In where
  | a | b
  deriving Repr, Leanto.EncodeJson

def lossyStep (s : Lossy) : In → Option Lossy
  | .a => if s.n == 0 then some ⟨1, false⟩ else none
  | .b => if s.n == 0 then some ⟨1, true⟩ else none

def honestStep (s : Honest) : In → Option Honest
  | .a => if s.n == 0 then some ⟨1, false⟩ else none
  | .b => if s.n == 0 then some ⟨1, true⟩ else none

@[leanto_machine] def lossy : Machine Lossy In where
  init := ⟨0, false⟩
  step := lossyStep
  inputs := [.a, .b]
  invariants := [⟨"notBad", fun s => !s.bad⟩]

def lossyTruth : Machine Honest In where
  init := ⟨0, false⟩
  step := honestStep
  inputs := [.a, .b]
  invariants := [⟨"notBad", fun s => !s.bad⟩]

end Fixtures.ReviewLossyBeq
