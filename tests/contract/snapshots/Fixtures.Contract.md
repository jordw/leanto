# Contracts of `Fixtures.Contract`

## `Fixtures.Contract.double` (Fixtures/Contract.lean:22): proved

- checked at the call: argument types only
- proved: Fixtures.Contract.Spec.doubleDoubles (Fixtures/Contract.lean; axioms: propext, Quot.sound)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.Contract.clamp` (Fixtures/Contract.lean:25): tested only

- checked at the call: argument types only
- tested only: Fixtures.Contract.Spec.clampBounded (Fixtures/Contract.lean)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.Contract.untouched` (Fixtures/Contract.lean:27): none

- checked at the call: argument types only
- specs: none
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.Contract.inc` (Fixtures/Contract.lean:29): proved

- checked at the call: argument types only
- proved: Fixtures.Contract.Spec.incDec (Fixtures/Contract.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.Contract.dec` (Fixtures/Contract.lean:31): proved

- checked at the call: argument types only
- proved: Fixtures.Contract.Spec.incDec (Fixtures/Contract.lean; axioms: propext)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.Contract.viaHelper` (Fixtures/Contract.lean:33): proved

- checked at the call: argument types only
- proved: Fixtures.Contract.Spec.smallWhenAdded (Fixtures/Contract.lean; through Fixtures.Contract.Spec.Small; axioms: propext, Quot.sound)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.Contract.succeeds` (Fixtures/Contract.lean:35): none

- checked at the call: argument types only
- assumes `Fixtures.Contract.succeeds`: only in the hypotheses of Fixtures.Contract.Spec.underSucceeds (Fixtures/Contract.lean)
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.Contract.lease` (Fixtures/Contract.lean:37): none

- checked at the call: `ms` is a Nat53 (below 2^53) (in ts, rb, py, java, go; not in rs)
- checked at the call: `spare` is a Nat53 (below 2^53) (in py, java, go; not in ts, rb, rs)
- specs: none
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.Contract.leasePlain` (Fixtures/Contract.lean:40): none

- checked at the call: argument types only
- specs: none
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.Contract.pickCell` (Fixtures/Contract.lean:47): none

- checked at the call: argument types only
- not checked at the call (Lean's signature requires it): `i : Fin 3`; `xs : Vector Nat 3`
- specs: none
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

## `Fixtures.Contract.posValue` (Fixtures/Contract.lean:49): none

- checked at the call: argument types only
- refined argument types (checked when a value is built or decoded, not at every call): `p`: Fixtures.Contract.Pos (pos : n > 0)
- specs: none
- translation: tested against Lean (conformance vectors); the proofs are about the Lean definition

