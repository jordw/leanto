import Leanto

/-! `leanto check` does not accept a state type whose `BEq` is not lawful.

`Lossy`'s `BEq` and `Hashable` ignore the `bad` field, so a search would take
the two states `⟨1, false⟩` and `⟨1, true⟩` for one, never reach the state
that breaks `notBad`, and say OK; the certificate re-check uses the same
`BEq`, so it would agree. The soundness theorems of Machine.lean need
`LawfulBEq`, so `@[leanto_machine]` refuses the machine at elaboration.
Building this module passes only if it does (`#guard_msgs`). -/

namespace Fixtures.ReviewLossyBeq

open Leanto

structure Lossy where
  n : Nat
  bad : Bool
  deriving Repr, Leanto.EncodeJson

instance : BEq Lossy := ⟨fun a b => a.n == b.n⟩
instance : Hashable Lossy := ⟨fun a => hash a.n⟩

inductive In where
  | a | b
  deriving Repr, DecidableEq, Leanto.EncodeJson

def lossyStep (s : Lossy) : In → Option Lossy
  | .a => if s.n == 0 then some ⟨1, false⟩ else none
  | .b => if s.n == 0 then some ⟨1, true⟩ else none

/--
error: @[leanto_machine]: Fixtures.ReviewLossyBeq.lossy: the type Lossy needs a LawfulBEq instance for its BEq (`deriving DecidableEq` gives one; so does `deriving instance LawfulBEq for ...`). The checker's soundness theorems assume it: a BEq that tells states apart wrongly can hide a failing state
-/
#guard_msgs in
@[leanto_machine] def lossy : Machine Lossy In where
  init := ⟨0, false⟩
  step := lossyStep
  inputs := [.a, .b]
  invariants := [⟨"notBad", fun s => !s.bad⟩]

end Fixtures.ReviewLossyBeq
