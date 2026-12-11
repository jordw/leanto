# Contracts of `Fixtures.ContractKits`

## `Fixtures.ContractKits.plain` (Fixtures/ContractKits.lean:80): proved

- checked at the call: argument types only
- proved: Fixtures.ContractKits.Spec.plainGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.precond` (Fixtures/ContractKits.lean:81): proved

- checked at the call: argument types only
- proved: Fixtures.ContractKits.Spec.precondShrinks (Fixtures/ContractKits.lean; axioms: propext, Quot.sound)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.dataFn` (Fixtures/ContractKits.lean:82): proved

- checked at the call: argument types only
- proved: Fixtures.ContractKits.Spec.dataFnGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.inConclusion` (Fixtures/ContractKits.lean:83): proved

- checked at the call: argument types only
- proved: Fixtures.ContractKits.Spec.inConclusionGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.link` (Fixtures/ContractKits.lean:84): proved

- checked at the call: argument types only
- proved: Fixtures.ContractKits.Spec.linkGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.netOnly` (Fixtures/ContractKits.lean:85): proved under assumptions

- checked at the call: argument types only
- proved under assumptions: Fixtures.ContractKits.Spec.netOnlyGrows (Fixtures/ContractKits.lean; kit Fixtures.ContractKits.NetKit, which excludes misdelivery; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.both` (Fixtures/ContractKits.lean:86): proved under assumptions

- checked at the call: argument types only
- proved under assumptions: Fixtures.ContractKits.Spec.bothGrows (Fixtures/ContractKits.lean; kit Fixtures.ContractKits.NetKit, which excludes misdelivery; kit Fixtures.ContractKits.StoreKit, which excludes tornWrite; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.viaHelper` (Fixtures/ContractKits.lean:87): proved under assumptions

- checked at the call: argument types only
- proved under assumptions: Fixtures.ContractKits.Spec.viaHelperGrows (Fixtures/ContractKits.lean; through Fixtures.ContractKits.Spec.UnderNet; kit Fixtures.ContractKits.NetKit, which excludes misdelivery; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.mixed` (Fixtures/ContractKits.lean:88): proved

- checked at the call: argument types only
- proved: Fixtures.ContractKits.Spec.mixedPlain (Fixtures/ContractKits.lean; axioms: propext)
- proved under assumptions: Fixtures.ContractKits.Spec.mixedKit (Fixtures/ContractKits.lean; kit Fixtures.ContractKits.NetKit, which excludes misdelivery; axioms: propext, Quot.sound)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.testedKit` (Fixtures/ContractKits.lean:89): tested only

- checked at the call: argument types only
- tested only: Fixtures.ContractKits.Spec.testedKitGrows (Fixtures/ContractKits.lean; kit Fixtures.ContractKits.NetKit, which excludes misdelivery)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.fakeKit` (Fixtures/ContractKits.lean:90): proved under assumptions

- checked at the call: argument types only
- proved under assumptions (unresolved: `Fixtures.ContractKits.FakeKit.Faults`): Fixtures.ContractKits.Spec.fakeKitGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.byAssum` (Fixtures/ContractKits.lean:91): proved under assumptions

- checked at the call: argument types only
- proved under assumptions (unresolved: `Fixtures.ContractKits.Assumptions`): Fixtures.ContractKits.Spec.byAssumGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.byField` (Fixtures/ContractKits.lean:92): proved under assumptions

- checked at the call: argument types only
- proved under assumptions (unresolved: `Fixtures.ContractKits.Medium`): Fixtures.ContractKits.Spec.byFieldGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.byBinder` (Fixtures/ContractKits.lean:93): proved under assumptions

- checked at the call: argument types only
- proved under assumptions (unresolved: the variable `faultFree`): Fixtures.ContractKits.Spec.byBinderGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.byPredicate` (Fixtures/ContractKits.lean:94): proved under assumptions

- checked at the call: argument types only
- proved under assumptions (unresolved: a hypothesis about the variable `Net`): Fixtures.ContractKits.Spec.byPredicateGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

