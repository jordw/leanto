import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import Leanto.Json
import Leanto.JsonDecode
import Leanto.Workflow
import Leanto.Machine.Chunks
import Leanto.Machine.Search

namespace Leanto

namespace Machine

variable {σ ι : Type} (m : Machine σ ι)

/-! ## Symmetry reduction: the quotient machine and its lifting theorems

A machine may declare `canon`, a canonical representative per class of
symmetric states. The search then runs on the *quotient machine*
`quotientBy canon`: its initial state is `canon init`, its step is
`canon ∘ step`. Nothing here is proved about the search; the certificate
checks of the quotient are the ones above, and the theorems below lift their
verdicts to the original machine under `IsSymmetry`, whose fields are the
obligations of the declaration (never checked by leanto itself, only
sanity-audited, see `symAudit`). -/

/-- The machine over canonical representatives: `canon` applied to the
initial state and after every step. Same inputs, invariants and `settled`;
no liveness, no further reduction. -/
def quotientBy (c : σ → σ) : Machine σ ι :=
  { m with init := c m.init, step := fun s i => (m.step s i).map c,
           fair := [], strong := [], live := [], canon := none, symAudit := [],
           provedSymmetry := none }

/-- What a declared `canon` (here `c`) must satisfy. `rel s t` says `t` is
a symmetric image of `s` (an equivalence, `rel_symm` aside). `c` picks the
same representative for related states and a related one for each state;
invariants and `settled` do not tell related states apart; and the step
is simulated across related states (for permutations of nodes: the step at
a permuted state on the permuted input is the permuted step). -/
structure IsSymmetry (c : σ → σ) where
  rel : σ → σ → Prop
  rel_symm : ∀ {s t}, rel s t → rel t s
  canon_rel : ∀ s, rel s (c s)
  canon_eq : ∀ {s t}, rel s t → c s = c t
  inv_iff : ∀ {s t}, rel s t → (m.AllInvariants s ↔ m.AllInvariants t)
  settled_eq : ∀ {s t}, rel s t → m.settled s = m.settled t
  sim : ∀ {s t s' i}, rel s t → i ∈ m.inputs → m.step s i = some s' →
    ∃ j, j ∈ m.inputs ∧ ∃ t', m.step t j = some t' ∧ rel s' t'

/-- The usual way to get `IsSymmetry`: a group of symmetries acting on states
and inputs (`act`, `actI`; `inv g` the inverse of `g`), under which the inputs
list, the invariants and `settled` are closed, the step commutes, and `c`
picks a point of each orbit, the same one for every point of it. -/
structure GroupSymmetry (c : σ → σ) where
  G : Type
  act : G → σ → σ
  actI : G → ι → ι
  inv : G → G
  inv_act : ∀ g s, act (inv g) (act g s) = s
  inputs_closed : ∀ g i, i ∈ m.inputs → actI g i ∈ m.inputs
  step_comm : ∀ g s i, m.step (act g s) (actI g i) = (m.step s i).map (act g)
  invariants_symm : ∀ g s, m.AllInvariants (act g s) ↔ m.AllInvariants s
  settled_symm : ∀ g s, m.settled (act g s) = m.settled s
  canon_orbit : ∀ s, ∃ g, c s = act g s
  canon_inv : ∀ g s, c (act g s) = c s

/-- A group symmetry is a symmetry (`rel s t`: `t` is `s` acted on by some `g`). -/
def GroupSymmetry.isSymmetry {c : σ → σ} (S : m.GroupSymmetry c) : m.IsSymmetry c where
  rel s t := ∃ g, t = S.act g s
  rel_symm := by
    rintro s t ⟨g, rfl⟩
    exact ⟨S.inv g, (S.inv_act g s).symm⟩
  canon_rel s := S.canon_orbit s
  canon_eq := by
    rintro s t ⟨g, rfl⟩
    exact (S.canon_inv g s).symm
  inv_iff := by
    rintro s t ⟨g, rfl⟩
    exact (S.invariants_symm g s).symm
  settled_eq := by
    rintro s t ⟨g, rfl⟩
    exact (S.settled_symm g s).symm
  sim := by
    rintro s t s' i ⟨g, rfl⟩ hi hstep
    refine ⟨S.actI g i, S.inputs_closed g i hi, S.act g s', ?_, g, rfl⟩
    rw [S.step_comm, hstep]; rfl

/-- Every reachable state's canonical form is reachable in the quotient. -/
theorem reachable_canon {c : σ → σ} (S : m.IsSymmetry c) :
    ∀ {s : σ}, m.Reachable s → (m.quotientBy c).Reachable (c s) := by
  intro s hr
  induction hr with
  | init => exact Reachable.init
  | @step s s' i _ hi hstep ih =>
    obtain ⟨j, hj, t', ht', hrel⟩ := S.sim (S.canon_rel s) hi hstep
    rw [S.canon_eq hrel]
    exact Reachable.step ih hj (by simp [quotientBy, ht'])

/-- The lifting theorem for invariants. If the quotient machine's visited
set passes the certificate check, then for every reachable state of the
*original* machine: its canonical form is in the visited set, and every
invariant holds of it. -/
theorem invariant_of_symmetric_certificate [BEq σ] [LawfulBEq σ] {c : σ → σ}
    (S : m.IsSymmetry c) {visited : List σ}
    (h : (m.quotientBy c).checkCertificate visited = true) :
    ∀ {s : σ}, m.Reachable s → c s ∈ visited ∧ m.AllInvariants s := by
  intro s hr
  have h1 := (m.quotientBy c).checkCertificate_sound h (m.reachable_canon S hr)
  exact ⟨h1.1, (S.inv_iff (S.canon_rel s)).mpr h1.2⟩

/-- A settled state reachable in the quotient from `x` is reachable in the
original machine from every state related to `x`. -/
theorem reachesSettled_of_quotient {c : σ → σ} (S : m.IsSymmetry c) {x u : σ}
    (h : (m.quotientBy c).StepsTo x u) (hu : m.settled u = true) :
    ∀ {s : σ}, S.rel s x → m.ReachesSettled s := by
  induction h with
  | refl =>
    intro s hs
    exact ⟨s, StepsTo.refl, by rw [S.settled_eq hs]; exact hu⟩
  | @step x x' u i hi hstep _ ih =>
    intro s hs
    have hstep' : (m.step x i).map c = some x' := hstep
    cases hy : m.step x i with
    | none => simp [hy] at hstep'
    | some y =>
      rw [hy] at hstep'
      have hx' : c y = x' := Option.some.inj hstep'
      obtain ⟨j, hj, t', ht', hrel⟩ := S.sim (S.rel_symm hs) hi hy
      have : S.rel t' x' := by rw [← hx', S.canon_eq hrel]; exact S.canon_rel t'
      obtain ⟨w, hw, hws⟩ := ih hu this
      exact ⟨w, StepsTo.step hj ht' hw, hws⟩

/-- The lifting theorem for "no stuck states": from the two certificates of
the quotient, a settled state is reachable from every reachable state of the
original machine. -/
theorem reachesSettled_of_symmetric_certificates [BEq σ] [LawfulBEq σ] {c : σ → σ}
    (S : m.IsSymmetry c) {visited : List σ} {dist : List (σ × Nat)}
    (hcert : (m.quotientBy c).checkCertificate visited = true)
    (hsettle : (m.quotientBy c).checkSettleCertificate visited dist = true) :
    ∀ {s : σ}, m.Reachable s → m.ReachesSettled s := by
  intro s hr
  obtain ⟨u, hsteps, hu⟩ :=
    (m.quotientBy c).settled_of_certificates hcert hsettle (m.reachable_canon S hr)
  exact m.reachesSettled_of_quotient S hsteps hu (S.canon_rel s)

/-- What the symmetry-reduced certificate proves, in one statement: if the
visited set passes the quotient's certificate and `canon` is a symmetry,
every reachable state of the original machine has its canonical form
visited, satisfies every invariant, and reaches a settled state (given the
ranking certificate). -/
theorem symmetric_certificate_sound [BEq σ] [LawfulBEq σ] {c : σ → σ}
    (S : m.IsSymmetry c) {visited : List σ} {dist : List (σ × Nat)}
    (hcert : (m.quotientBy c).checkCertificate visited = true)
    (hsettle : (m.quotientBy c).checkSettleCertificate visited dist = true) :
    ∀ {s : σ}, m.Reachable s →
      c s ∈ visited ∧ m.AllInvariants s ∧ m.ReachesSettled s :=
  fun hr => ⟨(m.invariant_of_symmetric_certificate S hcert hr).1,
    (m.invariant_of_symmetric_certificate S hcert hr).2,
    m.reachesSettled_of_symmetric_certificates S hcert hsettle hr⟩

/-- The visited set of the quotient's search, checked: the symmetric
analogue of `certified` (`by native_decide`, compiler-trusted). -/
def certifiedBy [BEq σ] [Hashable σ] (c : σ → σ) : Bool :=
  (m.quotientBy c).checkCertificate (m.quotientBy c).bfs.visitedList

/-- `symmetric_certificate_sound`'s invariant half, from `certifiedBy`. -/
theorem invariant_of_certifiedBy [BEq σ] [LawfulBEq σ] [Hashable σ] {c : σ → σ}
    (S : m.IsSymmetry c) (h : m.certifiedBy c = true) :
    ∀ {s : σ}, m.Reachable s → m.AllInvariants s :=
  fun hr => (m.invariant_of_symmetric_certificate S h hr).2

/-! ## Symmetry on well-formed states (`IsSymmetryOn`)

`IsSymmetry` quantifies over *every* state of the type, and a machine whose
state type admits ill-formed values (a worker list of the wrong length, a
ballot naming an acceptor) can make it simply false there, while every
obligation holds on the states the machine can actually reach. `IsSymmetryOn`
is the same structure with every obligation restricted to a predicate `Good`
(typically `Reachable`, or a well-formedness condition every reachable state
satisfies): `canon` must pick a related representative of each `Good` state
only, and the step must stay inside `Good`. The lifting theorems below are
the `IsSymmetry` ones with `Good` carried through, and are what a machine
whose raw `IsSymmetry` is false on ill-formed states proves instead. -/

/-- What a declared `canon` (here `c`) must satisfy on `Good` states. -/
structure IsSymmetryOn (Good : σ → Prop) (c : σ → σ) where
  rel : σ → σ → Prop
  good_rel : ∀ {s t}, rel s t → Good s ∧ Good t
  rel_symm : ∀ {s t}, rel s t → rel t s
  canon_rel : ∀ {s}, Good s → rel s (c s)
  canon_eq : ∀ {s t}, rel s t → c s = c t
  inv_iff : ∀ {s t}, rel s t → (m.AllInvariants s ↔ m.AllInvariants t)
  settled_eq : ∀ {s t}, rel s t → m.settled s = m.settled t
  sim : ∀ {s t s' i}, rel s t → i ∈ m.inputs → m.step s i = some s' →
    ∃ j, j ∈ m.inputs ∧ ∃ t', m.step t j = some t' ∧ rel s' t'
  good_init : Good m.init
  good_step : ∀ {s s' i}, Good s → i ∈ m.inputs → m.step s i = some s' → Good s'

/-- Naming a proved symmetry (`provedSymmetry`) does not change any
`IsSymmetryOn` obligation: the fields mention only `init`, `step`,
`inputs`, `invariants` and `settled` of the machine, all of which a
structure update of `provedSymmetry` leaves definitionally unchanged,
so the same proof terms serve the updated machine. This is what lets
a machine attach its proof's name (`Machine.provedSymmetry`) to a
machine value built by a generic constructor, without reproving the
symmetry for the updated value. -/
def IsSymmetryOn.withProvedSymmetry {Good : σ → Prop} {c : σ → σ}
    (S : m.IsSymmetryOn Good c) (ps : Option String) :
    ({ m with provedSymmetry := ps }).IsSymmetryOn Good c where
  rel := S.rel
  good_rel := S.good_rel
  rel_symm := S.rel_symm
  canon_rel := S.canon_rel
  canon_eq := S.canon_eq
  inv_iff := S.inv_iff
  settled_eq := S.settled_eq
  sim := S.sim
  good_init := S.good_init
  good_step := S.good_step

/-- Transport an `IsSymmetryOn` across two canonical-choice
functions that agree on `Good` states: only `canon_rel` and
`canon_eq` mention the choice function, and both follow from the
agreement (related states are `Good` by `good_rel`). This is how a
machine whose search uses a cheaper-but-equal-on-`Good` `canon`
(e.g. a fingerprint-first fold) reuses a proof written for the
direct one. -/
def IsSymmetryOn.of_canon_eq_on_good {Good : σ → Prop} {c₁ c₂ : σ → σ}
    (S : m.IsSymmetryOn Good c₁) (heq : ∀ s, Good s → c₂ s = c₁ s) :
    m.IsSymmetryOn Good c₂ where
  rel := S.rel
  good_rel := S.good_rel
  rel_symm := S.rel_symm
  canon_rel := by
    intro s hs
    rw [heq s hs]
    exact S.canon_rel hs
  canon_eq := by
    intro s t hr
    rw [heq s (S.good_rel hr).1, heq t (S.good_rel hr).2]
    exact S.canon_eq hr
  inv_iff := S.inv_iff
  settled_eq := S.settled_eq
  sim := S.sim
  good_init := S.good_init
  good_step := S.good_step

/-- Every reachable state is `Good`. -/
theorem reachable_good_on {Good : σ → Prop} {c : σ → σ} (S : m.IsSymmetryOn Good c) :
    ∀ {s : σ}, m.Reachable s → Good s := by
  intro s hr
  induction hr with
  | init => exact S.good_init
  | @step s s' i _ hi hstep ih => exact S.good_step ih hi hstep

/-- Every reachable state's canonical form is reachable in the quotient. -/
theorem reachable_canon_on {Good : σ → Prop} {c : σ → σ} (S : m.IsSymmetryOn Good c) :
    ∀ {s : σ}, m.Reachable s → (m.quotientBy c).Reachable (c s) := by
  intro s hr
  induction hr with
  | init => exact Reachable.init
  | @step s s' i hs hi hstep ih =>
    obtain ⟨j, hj, t', ht', hrel⟩ :=
      S.sim (S.canon_rel (m.reachable_good_on S hs)) hi hstep
    rw [S.canon_eq hrel]
    exact Reachable.step ih hj (by simp [quotientBy, ht'])

/-- The lifting theorem for invariants, on `Good` states. -/
theorem invariant_of_symmetric_certificate_on [BEq σ] [LawfulBEq σ]
    {Good : σ → Prop} {c : σ → σ} (S : m.IsSymmetryOn Good c) {visited : List σ}
    (h : (m.quotientBy c).checkCertificate visited = true) :
    ∀ {s : σ}, m.Reachable s → c s ∈ visited ∧ m.AllInvariants s := by
  intro s hr
  have h1 := (m.quotientBy c).checkCertificate_sound h (m.reachable_canon_on S hr)
  exact ⟨h1.1, (S.inv_iff (S.canon_rel (m.reachable_good_on S hr))).mpr h1.2⟩

/-- A settled state reachable in the quotient from `x` is reachable in the
original machine from every `Good` state related to `x`. -/
theorem reachesSettled_of_quotient_on {Good : σ → Prop} {c : σ → σ}
    (S : m.IsSymmetryOn Good c) {x u : σ}
    (h : (m.quotientBy c).StepsTo x u) (hu : m.settled u = true) :
    ∀ {s : σ}, S.rel s x → m.ReachesSettled s := by
  induction h with
  | refl =>
    intro s hs
    exact ⟨s, StepsTo.refl, by rw [S.settled_eq hs]; exact hu⟩
  | @step x x' u i hi hstep _ ih =>
    intro s hs
    have hstep' : (m.step x i).map c = some x' := hstep
    cases hy : m.step x i with
    | none => simp [hy] at hstep'
    | some y =>
      rw [hy] at hstep'
      have hx' : c y = x' := Option.some.inj hstep'
      obtain ⟨j, hj, t', ht', hrel⟩ := S.sim (S.rel_symm hs) hi hy
      have hrel' : S.rel t' x' := by
        rw [← hx', S.canon_eq hrel]
        exact S.canon_rel (S.good_rel hrel).2
      obtain ⟨w, hw, hws⟩ := ih hu hrel'
      exact ⟨w, StepsTo.step hj ht' hw, hws⟩

/-- The lifting theorem for "no stuck states", on `Good` states. -/
theorem reachesSettled_of_symmetric_certificates_on [BEq σ] [LawfulBEq σ]
    {Good : σ → Prop} {c : σ → σ} (S : m.IsSymmetryOn Good c) {visited : List σ}
    {dist : List (σ × Nat)}
    (hcert : (m.quotientBy c).checkCertificate visited = true)
    (hsettle : (m.quotientBy c).checkSettleCertificate visited dist = true) :
    ∀ {s : σ}, m.Reachable s → m.ReachesSettled s := by
  intro s hr
  obtain ⟨u, hsteps, hu⟩ :=
    (m.quotientBy c).settled_of_certificates hcert hsettle (m.reachable_canon_on S hr)
  exact m.reachesSettled_of_quotient_on S hsteps hu
    (S.canon_rel (m.reachable_good_on S hr))

/-- What the symmetry-reduced certificates prove, on `Good` states, in one
statement. -/
theorem symmetric_certificate_sound_on [BEq σ] [LawfulBEq σ]
    {Good : σ → Prop} {c : σ → σ} (S : m.IsSymmetryOn Good c) {visited : List σ}
    {dist : List (σ × Nat)}
    (hcert : (m.quotientBy c).checkCertificate visited = true)
    (hsettle : (m.quotientBy c).checkSettleCertificate visited dist = true) :
    ∀ {s : σ}, m.Reachable s →
      c s ∈ visited ∧ m.AllInvariants s ∧ m.ReachesSettled s :=
  fun hr => ⟨(m.invariant_of_symmetric_certificate_on S hcert hr).1,
    (m.invariant_of_symmetric_certificate_on S hcert hr).2,
    m.reachesSettled_of_symmetric_certificates_on S hcert hsettle hr⟩

/-- The end-to-end soundness statement for a machine whose symmetry is
proved (`provedSymmetry`, skipped runtime audit): the *fast* quotient
certificates `leanto check` re-checks (`checkCertificateFast` and
`checkSettleCertificateFast`, equal to the list certificates under a
lawful hash by `checkCertificateFast_eq` /
`checkSettleCertificateFast_eq`) plus a proof `S` of
`IsSymmetryOn Good c` give, for every reachable state of the
*unreduced* machine, that its canonical form was visited, every
invariant holds, and a settled state is reachable. This is the
statement the proved-symmetry fast path in `checkReduced` relies on:
the CLI checks that the named theorem has exactly the type
`m.IsSymmetryOn Good c` (for that machine and its `canon`) with
standard axioms only, and the certificate re-checks are the quotient
ones above. Counterexamples on the proved path are still lifted to
runs of the unreduced machine and replayed (`liftedTrace`). -/
theorem symmetric_certificate_sound_on_fast [BEq σ] [LawfulBEq σ] [Hashable σ]
    [EquivBEq σ] [LawfulHashable σ]
    {Good : σ → Prop} {c : σ → σ} (S : m.IsSymmetryOn Good c) {visited : List σ}
    {dist : List (σ × Nat)}
    (hcert : (m.quotientBy c).checkCertificateFast visited = true)
    (hsettle : (m.quotientBy c).checkSettleCertificateFast visited dist = true) :
    ∀ {s : σ}, m.Reachable s →
      c s ∈ visited ∧ m.AllInvariants s ∧ m.ReachesSettled s :=
  m.symmetric_certificate_sound_on S
    (by rwa [(m.quotientBy c).checkCertificateFast_eq] at hcert)
    (by rwa [(m.quotientBy c).checkSettleCertificateFast_eq] at hsettle)

/-- `symmetric_certificate_sound_on`'s invariant half, from `certifiedBy`. -/
theorem invariant_of_certifiedBy_on [BEq σ] [LawfulBEq σ] [Hashable σ]
    {Good : σ → Prop} {c : σ → σ} (S : m.IsSymmetryOn Good c)
    (h : m.certifiedBy c = true) :
    ∀ {s : σ}, m.Reachable s → m.AllInvariants s :=
  fun hr => (m.invariant_of_symmetric_certificate_on S h hr).2

end Machine

end Leanto
