import Leanto
import tests.fixtures.machine.ContractPositionsLib

/-!
Where a public function stands in a spec, through `let`, an applied lambda
and a helper the contract cannot unfold (Leanto/Contract.lean `scan`), and
what a kit hypothesis bounds (Leanto/ContractKits.lean). Run by
tests/contract/positions.sh with `--proofs tests.fixtures.machine.ContractPositions` only,
so tests.fixtures.machine.ContractPositionsLib is outside the spec modules.

Each of these specs only **assumes** its function (it is in a hypothesis):
each used to be printed as constraining it, so the function read "proved".
* `viaLet`: `let p := (letFn n = m); p → 2 ≤ m`
* `viaBeta`: `(fun q => q → 2 ≤ m) (betaFn n = m)`
* `viaOut`: `OutImplies (outFn n = m) (2 ≤ m)`, the helper not unfolded
* `viaIte`: `if iteFn n = 0 then True else …`: a case split, not a claim

Each of these kits assumes more than `NetKit.Faults.spec` (or a hypothesis
hidden behind a helper): **unresolved**, never "proved" or listed as
excluding only `misdelivery`.
* `kitStrict`: `f.le NetKit.strict = true` (in the kit's namespace)
* `kitQuiet`: `NetKit.quiet f` (likewise, a predicate)
* `kitLet`: `let b := NetKit.Faults.none; f.le b = true`
* `kitFalse`: `f.le NetKit.Faults.spec = false`
* `kitOut`: `OutImplies (reliableNetwork = true) …`

`control`: the function in the conclusion, plainly proved.
-/

open Leanto Fixtures.ContractPositionsLib Fixtures.ContractKits

namespace Fixtures.ContractPositions

@[leanto] def control (n : Nat) : Nat := n + 2
@[leanto] def letFn (n : Nat) : Nat := n + 2
@[leanto] def betaFn (n : Nat) : Nat := n + 2
@[leanto] def outFn (n : Nat) : Nat := n + 2
@[leanto] def iteFn (n : Nat) : Nat := n + 2
@[leanto] def kitStrict (n : Nat) : Nat := n + 1
@[leanto] def kitQuiet (n : Nat) : Nat := n + 1
@[leanto] def kitLet (n : Nat) : Nat := n + 1
@[leanto] def kitFalse (n : Nat) : Nat := n + 1
@[leanto] def kitOut (n : Nat) : Nat := n + 1

namespace Spec

def controlGrows : Prop := ∀ n, 2 ≤ control n
def viaLet : Prop := ∀ n m, let p := (letFn n = m); p → 2 ≤ m
def viaBeta : Prop := ∀ n m, (fun q : Prop => q → 2 ≤ m) (betaFn n = m)
def viaOut : Prop := ∀ n m, OutImplies (outFn n = m) (2 ≤ m)
def viaIte : Prop := ∀ n, if iteFn n = 0 then True else True

def kitStrictGrows : Prop := ∀ f : NetKit.Faults, f.le NetKit.strict = true → ∀ n, n < kitStrict n
def kitQuietGrows : Prop :=
  ∀ f : NetKit.Faults, f.le NetKit.Faults.spec = true → NetKit.quiet f → ∀ n, n < kitQuiet n
def kitLetGrows : Prop :=
  ∀ f : NetKit.Faults, let b := NetKit.Faults.none; f.le b = true → ∀ n, n < kitLet n
def kitFalseGrows : Prop := ∀ f : NetKit.Faults, f.le NetKit.Faults.spec = false → ∀ n, n < kitFalse n
def kitOutGrows : Prop := OutImplies (reliableNetwork = true) (∀ n, n < kitOut n)

end Spec

theorem controlGrows : Spec.controlGrows := by intro n; simp [control]
theorem viaLet : Spec.viaLet := by intro n m; show letFn n = m → 2 ≤ m; intro h; subst h; simp [letFn]
theorem viaBeta : Spec.viaBeta := by intro n m; show betaFn n = m → 2 ≤ m; intro h; subst h; simp [betaFn]
theorem viaOut : Spec.viaOut := by intro n m h; subst h; simp [outFn]
theorem viaIte : Spec.viaIte := by intro n; split <;> trivial
theorem kitStrictGrows : Spec.kitStrictGrows := by intro _ _ n; simp [kitStrict]
theorem kitQuietGrows : Spec.kitQuietGrows := by intro _ _ _ n; simp [kitQuiet]
theorem kitLetGrows : Spec.kitLetGrows := by intro _ _ n; simp [kitLet]
theorem kitFalseGrows : Spec.kitFalseGrows := by intro _ _ n; simp [kitFalse]
theorem kitOutGrows : Spec.kitOutGrows := by intro _ n; simp [kitOut]

end Fixtures.ContractPositions
