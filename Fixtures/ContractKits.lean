import Leanto

/-! Assumption kits in the contract (M3, proposals/rpc-interface.md,
Leanto/ContractKits.lean): which specs are "proved under assumptions", and
which hypotheses are ordinary preconditions. Not imported by the root
`Fixtures`: nothing here is generated into the language trees.
`tests/contract/kits.sh` runs `leanto contract` on it and snapshots the result
(tests/contract/kits-snapshots).

The kits here are two structures named `Faults` with a `Faults.spec`
(`NetKit`, `StoreKit`), as `Examples.RaftKit` has; `FakeKit.Faults` has no
`spec`, so it is not a kit. Each function has one spec (the first is what its
name says) unless noted:

* `plain`: proved, no hypothesis: **proved**
* `precond`: an ordinary precondition (`0 < n →`): **proved** (no false positive)
* `dataFn`: a hypothesis about a bound *function* (`g 0 = 1`): **proved**
* `inConclusion`: `Faults.spec` only in the conclusion: **proved**
* `link`: an environment hypothesis with no kit and no word that gives it
  away (`Link.up`): **proved**, the documented false negative
* `netOnly`: a hypothesis on `NetKit.Faults`: **proved under assumptions**, NetKit
* `both`: hypotheses on both kits: both are listed
* `strictNone`, `strictField`, `strictWith`: the environment bounded by more
  than `Faults.spec` (`f.le Faults.none`; `f.le Faults.spec` and `f.loss =
  false`; `f.le { Faults.spec with loss := false }`): the proof assumes more
  than `Faults.spec` excludes, so the kit is **unresolved** (`… beyond its
  Faults.spec`), never listed as excluding only `misdelivery`
* `viaHelper`: the kit hypothesis is inside a helper predicate of the spec module
* `viaArg`, `viaArgNone`: the bound is an argument of a helper (`Under
  NetKit.Faults.spec p`, `Under NetKit.Faults.none p`): read in the position
  the helper gives it, so the first is NetKit and the second is **unresolved**
  (it used to be listed as excluding only what `Faults.spec` excludes)
* `mixed`: a plain proved spec and a kit spec: the function is `proved`, both listed
* `testedKit`: an unproved spec that takes a kit: **tested only**, the kit still shown
* `fakeKit`, `byAssum`, `byField`, `byBinder`, `byPredicate`: no kit resolves,
  but the hypothesis looks like an environment assumption: **proved under
  assumptions (unresolved: ...)**
-/

open Leanto

namespace Fixtures.ContractKits

/-! ### The kits -/

namespace NetKit
structure Faults where
  loss : Bool
  duplication : Bool
  misdelivery : Bool

def Faults.none : Faults := ⟨false, false, false⟩

/-- What the kit's model allows: loss and duplication, nothing else. -/
def Faults.spec : Faults := { Faults.none with loss := true, duplication := true }

def Faults.le (f g : Faults) : Bool :=
  (!f.loss || g.loss) && (!f.duplication || g.duplication) && (!f.misdelivery || g.misdelivery)
end NetKit

namespace StoreKit
structure Faults where
  tornWrite : Bool
  lostSync : Bool

def Faults.spec : Faults := ⟨false, true⟩

def Faults.le (f g : Faults) : Bool := (!f.tornWrite || g.tornWrite) && (!f.lostSync || g.lostSync)
end StoreKit

namespace FakeKit
/-- A `Faults` with no `spec`: not a kit. -/
structure Faults where
  flaky : Bool
end FakeKit

/-- Looks like an assumption by its name. -/
structure Assumptions where
  reliableNet : Bool

/-- Looks like one by a field's name. -/
structure Medium where
  lossy : Bool

/-- Nothing in this structure's names gives it away. -/
structure Link where
  up : Bool

/-! ### The functions -/

@[leanto] def plain (n : Nat) : Nat := n + 1
@[leanto] def precond (n : Nat) : Nat := n - 1
@[leanto] def dataFn (n : Nat) : Nat := n + 1
@[leanto] def inConclusion (n : Nat) : Nat := n + 1
@[leanto] def link (n : Nat) : Nat := n + 1
@[leanto] def netOnly (n : Nat) : Nat := n + 1
@[leanto] def both (n : Nat) : Nat := n + 1
@[leanto] def viaHelper (n : Nat) : Nat := n + 1
@[leanto] def mixed (n : Nat) : Nat := n + 1
@[leanto] def testedKit (n : Nat) : Nat := n + 1
@[leanto] def fakeKit (n : Nat) : Nat := n + 1
@[leanto] def byAssum (n : Nat) : Nat := n + 1
@[leanto] def byField (n : Nat) : Nat := n + 1
@[leanto] def byBinder (n : Nat) : Nat := n + 1
@[leanto] def byPredicate (n : Nat) : Nat := n + 1
@[leanto] def strictNone (n : Nat) : Nat := n + 1
@[leanto] def strictField (n : Nat) : Nat := n + 1
@[leanto] def strictWith (n : Nat) : Nat := n + 1
@[leanto] def viaArg (n : Nat) : Nat := n + 1
@[leanto] def viaArgNone (n : Nat) : Nat := n + 1

namespace Spec

def plainGrows : Prop := ∀ n, n < plain n
def precondShrinks : Prop := ∀ n, 0 < n → precond n < n
def dataFnGrows : Prop := ∀ (g : Nat → Nat), g 0 = 1 → ∀ n, n < dataFn n
def inConclusionGrows : Prop := ∀ n, n < inConclusion n ∧ NetKit.Faults.spec.loss = true
def linkGrows : Prop := ∀ l : Link, l.up = true → ∀ n, n < link n
def netOnlyGrows : Prop := ∀ f : NetKit.Faults, f.le NetKit.Faults.spec = true → ∀ n, n < netOnly n
def bothGrows : Prop :=
  ∀ (f : NetKit.Faults) (g : StoreKit.Faults), f.le NetKit.Faults.spec = true →
    g.le StoreKit.Faults.spec = true → ∀ n, n < both n

/-- A helper predicate that takes the kit's `Faults`. -/
def UnderNet (n : Nat) : Prop := ∀ f : NetKit.Faults, f.le NetKit.Faults.spec = true → n < viaHelper n
def viaHelperGrows : Prop := ∀ n, UnderNet n

def mixedPlain : Prop := ∀ n, n < mixed n
def mixedKit : Prop := ∀ f : NetKit.Faults, f.le NetKit.Faults.spec = true → ∀ n, n < mixed n + 1

/-- Checked by tests only; takes the kit. -/
@[leanto_unproved] def testedKitGrows : Prop :=
  ∀ f : NetKit.Faults, f.le NetKit.Faults.spec = true → ∀ n, n < testedKit n

def fakeKitGrows : Prop := ∀ f : FakeKit.Faults, f.flaky = false → ∀ n, n < fakeKit n
def byAssumGrows : Prop := ∀ a : Assumptions, a.reliableNet = true → ∀ n, n < byAssum n
def byFieldGrows : Prop := ∀ m : Medium, m.lossy = false → ∀ n, n < byField n
def byBinderGrows : Prop := ∀ (faultFree : Bool), faultFree = true → ∀ n, n < byBinder n
def byPredicateGrows : Prop := ∀ (Net : Nat → Prop), Net 0 → ∀ n, n < byPredicate n
def strictNoneGrows : Prop := ∀ f : NetKit.Faults, f.le NetKit.Faults.none = true → ∀ n, n < strictNone n
def strictFieldGrows : Prop :=
  ∀ f : NetKit.Faults, f.le NetKit.Faults.spec = true → f.loss = false → ∀ n, n < strictField n
def strictWithGrows : Prop :=
  ∀ f : NetKit.Faults, f.le { NetKit.Faults.spec with loss := false } = true → ∀ n, n < strictWith n

/-- A helper that takes the bound as an argument. -/
def Under (bound : NetKit.Faults) (p : Prop) : Prop := ∀ f : NetKit.Faults, f.le bound = true → p
def viaArgGrows : Prop := Under NetKit.Faults.spec (∀ n, n < viaArg n)
def viaArgNoneGrows : Prop := Under NetKit.Faults.none (∀ n, n < viaArgNone n)

end Spec

theorem plainGrows : Spec.plainGrows := by intro n; simp [plain]
theorem precondShrinks : Spec.precondShrinks := by intro n h; simp [precond]; omega
theorem dataFnGrows : Spec.dataFnGrows := by intro g _ n; simp [dataFn]
theorem inConclusionGrows : Spec.inConclusionGrows := by
  intro n; exact ⟨by simp [inConclusion], rfl⟩
theorem linkGrows : Spec.linkGrows := by intro l _ n; simp [link]
theorem netOnlyGrows : Spec.netOnlyGrows := by intro f _ n; simp [netOnly]
theorem bothGrows : Spec.bothGrows := by intro f g _ _ n; simp [both]
theorem viaHelperGrows : Spec.viaHelperGrows := by intro n f _; simp [viaHelper]
theorem mixedPlain : Spec.mixedPlain := by intro n; simp [mixed]
theorem mixedKit : Spec.mixedKit := by intro f _ n; simp [mixed]; omega
theorem fakeKitGrows : Spec.fakeKitGrows := by intro f _ n; simp [fakeKit]
theorem byAssumGrows : Spec.byAssumGrows := by intro a _ n; simp [byAssum]
theorem byFieldGrows : Spec.byFieldGrows := by intro m _ n; simp [byField]
theorem byBinderGrows : Spec.byBinderGrows := by intro b _ n; simp [byBinder]
theorem byPredicateGrows : Spec.byPredicateGrows := by intro P _ n; simp [byPredicate]
theorem strictNoneGrows : Spec.strictNoneGrows := by intro f _ n; simp [strictNone]
theorem strictFieldGrows : Spec.strictFieldGrows := by intro f _ _ n; simp [strictField]
theorem strictWithGrows : Spec.strictWithGrows := by intro f _ n; simp [strictWith]
theorem viaArgGrows : Spec.viaArgGrows := by intro f _ n; simp [viaArg]
theorem viaArgNoneGrows : Spec.viaArgNoneGrows := by intro f _ n; simp [viaArgNone]

end Fixtures.ContractKits
