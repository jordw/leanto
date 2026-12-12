# Contracts of `Fixtures.ContractKits`

## `Fixtures.ContractKits.plain` (Fixtures/ContractKits.lean:91): proved

- checked at the call: argument types only
- proved: Fixtures.ContractKits.Spec.plainGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.precond` (Fixtures/ContractKits.lean:92): proved

- checked at the call: argument types only
- proved: Fixtures.ContractKits.Spec.precondShrinks (Fixtures/ContractKits.lean; axioms: propext, Quot.sound)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.dataFn` (Fixtures/ContractKits.lean:93): proved

- checked at the call: argument types only
- proved: Fixtures.ContractKits.Spec.dataFnGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.inConclusion` (Fixtures/ContractKits.lean:94): proved

- checked at the call: argument types only
- proved: Fixtures.ContractKits.Spec.inConclusionGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.link` (Fixtures/ContractKits.lean:95): proved

- checked at the call: argument types only
- proved: Fixtures.ContractKits.Spec.linkGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.netOnly` (Fixtures/ContractKits.lean:96): proved under assumptions

- checked at the call: argument types only
- proved under assumptions: Fixtures.ContractKits.Spec.netOnlyGrows (Fixtures/ContractKits.lean; kit Fixtures.ContractKits.NetKit, which excludes misdelivery; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.both` (Fixtures/ContractKits.lean:97): proved under assumptions

- checked at the call: argument types only
- proved under assumptions: Fixtures.ContractKits.Spec.bothGrows (Fixtures/ContractKits.lean; kit Fixtures.ContractKits.NetKit, which excludes misdelivery; kit Fixtures.ContractKits.StoreKit, which excludes tornWrite; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.viaHelper` (Fixtures/ContractKits.lean:98): proved under assumptions

- checked at the call: argument types only
- proved under assumptions: Fixtures.ContractKits.Spec.viaHelperGrows (Fixtures/ContractKits.lean; through Fixtures.ContractKits.Spec.UnderNet; kit Fixtures.ContractKits.NetKit, which excludes misdelivery; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.mixed` (Fixtures/ContractKits.lean:99): proved

- checked at the call: argument types only
- proved: Fixtures.ContractKits.Spec.mixedPlain (Fixtures/ContractKits.lean; axioms: propext)
- proved under assumptions: Fixtures.ContractKits.Spec.mixedKit (Fixtures/ContractKits.lean; kit Fixtures.ContractKits.NetKit, which excludes misdelivery; axioms: propext, Quot.sound)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.testedKit` (Fixtures/ContractKits.lean:100): tested only

- checked at the call: argument types only
- tested only: Fixtures.ContractKits.Spec.testedKitGrows (Fixtures/ContractKits.lean; kit Fixtures.ContractKits.NetKit, which excludes misdelivery)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.fakeKit` (Fixtures/ContractKits.lean:101): proved under assumptions

- checked at the call: argument types only
- proved under assumptions (unresolved: `Fixtures.ContractKits.FakeKit.Faults`): Fixtures.ContractKits.Spec.fakeKitGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.byAssum` (Fixtures/ContractKits.lean:102): proved under assumptions

- checked at the call: argument types only
- proved under assumptions (unresolved: `Fixtures.ContractKits.Assumptions`): Fixtures.ContractKits.Spec.byAssumGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.byField` (Fixtures/ContractKits.lean:103): proved under assumptions

- checked at the call: argument types only
- proved under assumptions (unresolved: `Fixtures.ContractKits.Medium`): Fixtures.ContractKits.Spec.byFieldGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.byBinder` (Fixtures/ContractKits.lean:104): proved under assumptions

- checked at the call: argument types only
- proved under assumptions (unresolved: the variable `faultFree`): Fixtures.ContractKits.Spec.byBinderGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.byPredicate` (Fixtures/ContractKits.lean:105): proved under assumptions

- checked at the call: argument types only
- proved under assumptions (unresolved: a hypothesis about the variable `Net`): Fixtures.ContractKits.Spec.byPredicateGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.strictNone` (Fixtures/ContractKits.lean:106): proved under assumptions

- checked at the call: argument types only
- proved under assumptions (unresolved: kit `Fixtures.ContractKits.NetKit` beyond its Faults.spec (`Fixtures.ContractKits.NetKit.Faults.le`, `Fixtures.ContractKits.NetKit.Faults.none`)): Fixtures.ContractKits.Spec.strictNoneGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.strictField` (Fixtures/ContractKits.lean:107): proved under assumptions

- checked at the call: argument types only
- proved under assumptions (unresolved: kit `Fixtures.ContractKits.NetKit` beyond its Faults.spec (`Fixtures.ContractKits.NetKit.Faults.loss`)): Fixtures.ContractKits.Spec.strictFieldGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.strictWith` (Fixtures/ContractKits.lean:108): proved under assumptions

- checked at the call: argument types only
- proved under assumptions (unresolved: kit `Fixtures.ContractKits.NetKit` beyond its Faults.spec (`Fixtures.ContractKits.NetKit.Faults.duplication`, `Fixtures.ContractKits.NetKit.Faults.le`, `Fixtures.ContractKits.NetKit.Faults.misdelivery`, `Fixtures.ContractKits.NetKit.Faults.mk`, `Fixtures.ContractKits.NetKit.Faults.spec`)): Fixtures.ContractKits.Spec.strictWithGrows (Fixtures/ContractKits.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.viaArg` (Fixtures/ContractKits.lean:109): proved under assumptions

- checked at the call: argument types only
- proved under assumptions: Fixtures.ContractKits.Spec.viaArgGrows (Fixtures/ContractKits.lean; through Fixtures.ContractKits.Spec.Under; kit Fixtures.ContractKits.NetKit, which excludes misdelivery; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.ContractKits.viaArgNone` (Fixtures/ContractKits.lean:110): proved under assumptions

- checked at the call: argument types only
- proved under assumptions (unresolved: kit `Fixtures.ContractKits.NetKit` beyond its Faults.spec (`Fixtures.ContractKits.NetKit.Faults.le`, `Fixtures.ContractKits.NetKit.Faults.none`)): Fixtures.ContractKits.Spec.viaArgNoneGrows (Fixtures/ContractKits.lean; through Fixtures.ContractKits.Spec.Under; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

