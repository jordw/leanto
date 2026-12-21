import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import Leanto.Json
import Leanto.JsonDecode
import Leanto.Workflow
import Leanto.Machine.Chunks
import Leanto.Machine.Liveness

namespace Leanto

namespace Machine

variable {σ ι : Type} (m : Machine σ ι)

/-! ## Fair runs, and a certificate for a liveness pass

What "a property holds under the machine's fairness" means, precisely, and
a decidable check whose acceptance implies it (`live_sound`), so a pass is
no longer only the search's word.

A **run** of the bounded model is an infinite sequence of states with the
input taken at each position (`Run`): position `n` is an enabled step on an
input *from the list*, or, only where no input in the list is enabled, a
stutter (`none`: the machine has stopped and stays). A finite run ending in
a stop is the run that stutters from its last state on (`FiniteRun.toRun`).
A run is *fair* if it is weakly fair for every class of `fair` and strongly
fair for every class of `strong`. The property `Holds` is `◇goal` from the
initial state (`trigger := none`) or `□(trigger → ◇goal)`.

The certificate (`LiveCert`) ranks the `¬goal` states reachable from a
trigger state inside `¬goal`. Each gets a vector of Nats (a path in a tree
of strongly connected components, `LiveGraph.decompose`) and each tree node
a kind. Its check, per ranked state `s` with vector `v`:
* `s` is not a stop, `v` is not empty and no longer than `strong.length + 1`;
* every proper non-empty prefix of `v` is a strong node (`sf`);
* the node `v` itself is `trivial`, or `wf c` with class `c` enabled at `s`,
  or `sf c` with class `c` enabled at `s`;
* for each enabled input `i` leading to `s'` outside `goal`: `s'` is ranked
  with vector `v'`, at the level where `v` and `v'` first differ `v'` is
  lower (a vector that is a prefix of the other differs nowhere), and for
  every non-empty prefix `p` common to `v` and `v'`: `p` is not `trivial`
  and `i` is not in the class `p` names.
And every reachable trigger state outside `goal` is ranked.
A fair run staying outside `goal` forever is then refuted by descending the
tree (`no_stay`): at each node either the run is at a cut-off state (the
node's own vector) infinitely often, which makes a strong class enabled
infinitely often yet never taken inside the node, or a weak class enabled
all along and never taken; or it eventually stays in one child. -/

/-- A run of the bounded model: the state and the input taken at each
position (`none`: a stutter at a stop). -/
structure Run (σ ι : Type) where
  st : Nat → σ
  inp : Nat → Option ι

/-- Position `n`'s transition: an enabled step on an input from the list,
or (`none`) a stutter, allowed only where no input in the list is enabled. -/
def StepAt (s : σ) (a : Option ι) (s' : σ) : Prop :=
  match a with
  | some i => i ∈ m.inputs ∧ m.step s i = some s'
  | none => (∀ i ∈ m.inputs, m.step s i = none) ∧ s' = s

/-- A run of `m`: from `init`, every position a step or a stop-stutter. -/
def IsRun (ρ : Run σ ι) : Prop :=
  ρ.st 0 = m.init ∧ ∀ n, m.StepAt (ρ.st n) (ρ.inp n) (ρ.st (n + 1))

/-- A run takes an input of the class at position `n`. -/
def Run.Taken (ρ : Run σ ι) (c : FairAction ι) (n : Nat) : Prop :=
  ∃ i, ρ.inp n = some i ∧ c.member i = true

/-- Weak fairness for `c`: enabled at every state from some point on
implies taken infinitely often. -/
def WeaklyFair (c : FairAction ι) (ρ : Run σ ι) : Prop :=
  (∃ N, ∀ n, N ≤ n → m.classEnabled c (ρ.st n) = true) → ∀ N, ∃ n, N ≤ n ∧ ρ.Taken c n

/-- Strong fairness for `c`: enabled infinitely often implies taken
infinitely often. -/
def StronglyFair (c : FairAction ι) (ρ : Run σ ι) : Prop :=
  (∀ N, ∃ n, N ≤ n ∧ m.classEnabled c (ρ.st n) = true) → ∀ N, ∃ n, N ≤ n ∧ ρ.Taken c n

/-- A fair run: weakly fair for every class of `fair`, strongly fair for
every class of `strong`. -/
def Fair (ρ : Run σ ι) : Prop :=
  (∀ c ∈ m.fair, m.WeaklyFair c ρ) ∧ (∀ c ∈ m.strong, m.StronglyFair c ρ)

/-- The trigger of `l` at position `n` in state `s`: for `◇goal` only the
initial position. -/
def Trig (l : Liveness σ) (n : Nat) (s : σ) : Prop :=
  match l.trigger with
  | none => n = 0
  | some f => f s = true

/-- The property on a run: after every trigger, a goal state follows
(possibly the trigger state itself). -/
def Holds (l : Liveness σ) (ρ : Run σ ι) : Prop :=
  ∀ k, Trig l k (ρ.st k) → ∃ j, k ≤ j ∧ l.goal (ρ.st j) = true

/-- A finite run: `len` steps on inputs from the list, ending in a state
where no input in the list is enabled. -/
structure FiniteRun (σ ι : Type) where
  len : Nat
  st : Nat → σ
  inp : Nat → ι

/-- A finite run of `m`. -/
def FiniteRun.Valid (f : FiniteRun σ ι) : Prop :=
  f.st 0 = m.init ∧
  (∀ k, k < f.len → f.inp k ∈ m.inputs ∧ m.step (f.st k) (f.inp k) = some (f.st (k + 1))) ∧
  ∀ i ∈ m.inputs, m.step (f.st f.len) i = none

/-- The infinite run a finite run stands for: it stutters at its stop. -/
def FiniteRun.toRun (f : FiniteRun σ ι) : Run σ ι :=
  ⟨fun k => f.st (min k f.len), fun k => if k < f.len then some (f.inp k) else none⟩

theorem FiniteRun.toRun_isRun {f : FiniteRun σ ι} (h : f.Valid m) : m.IsRun f.toRun := by
  obtain ⟨h0, hs, hend⟩ := h
  refine ⟨by simpa [FiniteRun.toRun] using h0, fun n => ?_⟩
  by_cases hn : n < f.len
  · have h1 : min n f.len = n := by omega
    have h2 : min (n + 1) f.len = n + 1 := by omega
    simp only [StepAt, FiniteRun.toRun, h1, h2, hn, ↓reduceIte]
    exact hs n hn
  · have h1 : min n f.len = f.len := by omega
    have h2 : min (n + 1) f.len = f.len := by omega
    simp only [StepAt, FiniteRun.toRun, h1, h2, hn, ↓reduceIte]
    exact ⟨hend, by first | rfl | trivial⟩

/-- Every state of a run is reachable. -/
theorem IsRun.reachable {ρ : Run σ ι} (h : m.IsRun ρ) : ∀ n, m.Reachable (ρ.st n) := by
  intro n
  induction n with
  | zero => rw [h.1]; exact Reachable.init
  | succ n ih =>
    have hs := h.2 n
    cases ha : ρ.inp n with
    | none => rw [ha] at hs; simp only [StepAt] at hs; rw [hs.2]; exact ih
    | some i => rw [ha] at hs; simp only [StepAt] at hs; exact Reachable.step ih hs.1 hs.2

/-- The first index at which two rank vectors part, and which one is lower:
a vector that is a prefix of the other differs nowhere. -/
def divOk : List Nat → List Nat → Bool
  | a :: as, b :: bs => if a == b then divOk as bs else decide (b < a)
  | _, _ => true

theorem divOk_append (p l l' : List Nat) : divOk (p ++ l) (p ++ l') = divOk l l' := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [divOk, ih]

/-- A non-empty prefix of `v` is `v.take (j + 1)` for some `j < v.length`. -/
theorem prefix_take {p v : List Nat} (hp : p ≠ []) (h : p <+: v) :
    ∃ j, j < v.length ∧ p = v.take (j + 1) := by
  refine ⟨p.length - 1, ?_, ?_⟩
  · have := h.length_le
    have : 0 < p.length := List.length_pos_iff.mpr hp
    omega
  · have hl : 0 < p.length := List.length_pos_iff.mpr hp
    have : p.length - 1 + 1 = p.length := by omega
    rw [this]
    exact List.prefix_iff_eq_take.mp h

/-- State obligations of the certificate check (see the section doc). -/
def certStateOk (kd : List Nat → Option CertKind) (s : σ) (v : List Nat) : Bool :=
  !v.isEmpty && decide (v.length ≤ m.strong.length + 1) &&
  m.inputs.any (fun i => (m.step s i).isSome) &&
  (List.range (v.length - 1)).all (fun j => match kd (v.take (j + 1)) with
    | some (.sf _) => true
    | _ => false) &&
  (match kd v with
   | some .trivial => true
   | some (.wf c) => (m.fair[c]?).any (m.classEnabled · s)
   | some (.sf c) => (m.strong[c]?).any (m.classEnabled · s)
   | none => false)

/-- Edge obligations: `v'` is lower where `v` and `v'` part, and on every
tree node common to both, the node is not `trivial` and the input is not
in its class. -/
def certEdgeOk (kd : List Nat → Option CertKind) (i : ι) (v v' : List Nat) : Bool :=
  divOk v v' && (List.range v.length).all fun j =>
    let p := v.take (j + 1)
    !p.isPrefixOf v' || (match kd p with
      | some .trivial => false
      | some (.wf c) => (m.fair[c]?).any (fun f => !f.member i)
      | some (.sf c) => (m.strong[c]?).any (fun f => !f.member i)
      | none => false)

/-- Every enabled step of `s` (rank `v`) either reaches `goal` or a ranked
state, by an edge `certEdgeOk` accepts. -/
def certEdgesOk (rk : σ → Option (List Nat)) (kd : List Nat → Option CertKind)
    (l : Liveness σ) (s : σ) (v : List Nat) : Bool :=
  m.inputs.all fun i => match m.step s i with
    | none => true
    | some s' => l.goal s' || (match rk s' with
      | none => false
      | some v' => m.certEdgeOk kd i v v')

/-- Every reachable trigger state outside `goal` is ranked. -/
def certTrigOk (rk : σ → Option (List Nat)) (l : Liveness σ) (visited : List σ) : Bool :=
  match l.trigger with
  | none => l.goal m.init || (rk m.init).isSome
  | some f => visited.all fun s => !f s || l.goal s || (rk s).isSome

/-- The certificate check, with the rank and the node kind as lookups. `ws`
lists the ranked states (soundness needs `rk s` to be `none` outside it). -/
def checkLiveCertWith (rk : σ → Option (List Nat)) (kd : List Nat → Option CertKind)
    (ws visited : List σ) (l : Liveness σ) : Bool :=
  ws.all (fun s => match rk s with
    | none => false
    | some v => m.certStateOk kd s v && m.certEdgesOk rk kd l s v) &&
  m.certTrigOk rk l visited

theorem certStateOk_spec {kd : List Nat → Option CertKind} {s : σ} {v : List Nat}
    (h : m.certStateOk kd s v = true) :
    v ≠ [] ∧ v.length ≤ m.strong.length + 1 ∧ (∃ i ∈ m.inputs, (m.step s i).isSome = true) ∧
    (∀ p, p ≠ [] → p <+: v → p ≠ v → ∃ c, kd p = some (.sf c)) ∧
    (kd v = some .trivial ∨
     (∃ c f, kd v = some (.wf c) ∧ m.fair[c]? = some f ∧ m.classEnabled f s = true) ∨
     (∃ c f, kd v = some (.sf c) ∧ m.strong[c]? = some f ∧ m.classEnabled f s = true)) := by
  unfold certStateOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨?_, by simpa using h2, ?_, ?_, ?_⟩
  · intro hv; subst hv; simp at h1
  · obtain ⟨i, hi, hs⟩ := List.any_eq_true.mp h3
    exact ⟨i, hi, hs⟩
  · intro p hp hpre hne
    obtain ⟨j, hj, hpj⟩ := prefix_take hp hpre
    have hlen : p.length < v.length := by
      have := hpre.length_le
      rcases Nat.lt_or_ge p.length v.length with h | h
      · exact h
      · exact absurd (hpre.eq_of_length (by omega)) hne
    have hjl : j < v.length - 1 := by
      have : p.length = j + 1 := by
        rw [hpj]; simp only [List.length_take]; omega
      omega
    have := List.all_eq_true.mp h4 j (List.mem_range.mpr hjl)
    rw [← hpj] at this
    cases hk : kd p with
    | none => rw [hk] at this; simp at this
    | some k =>
      cases k with
      | sf c => exact ⟨c, rfl⟩
      | trivial => rw [hk] at this; simp at this
      | wf c => rw [hk] at this; simp at this
  · cases hk : kd v with
    | none => simp [hk] at h5
    | some k =>
      cases k with
      | trivial => exact Or.inl rfl
      | wf c =>
        cases hf : m.fair[c]? with
        | none => simp [hk, hf] at h5
        | some f =>
          simp [hk, hf] at h5
          exact Or.inr (Or.inl ⟨c, f, rfl, hf, h5⟩)
      | sf c =>
        cases hf : m.strong[c]? with
        | none => simp [hk, hf] at h5
        | some f =>
          simp [hk, hf] at h5
          exact Or.inr (Or.inr ⟨c, f, rfl, hf, h5⟩)

theorem certEdgeOk_spec {kd : List Nat → Option CertKind} {i : ι} {v v' : List Nat}
    (h : m.certEdgeOk kd i v v' = true) :
    divOk v v' = true ∧ ∀ p, p ≠ [] → p <+: v → p <+: v' →
      (kd p ≠ some .trivial) ∧
      (∀ c f, kd p = some (.wf c) → m.fair[c]? = some f → f.member i = false) ∧
      (∀ c f, kd p = some (.sf c) → m.strong[c]? = some f → f.member i = false) := by
  unfold certEdgeOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hd, hall⟩ := h
  refine ⟨hd, fun p hp hpv hpv' => ?_⟩
  obtain ⟨j, hj, hpj⟩ := prefix_take hp hpv
  have := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
  simp only [← hpj] at this
  have hpre : p.isPrefixOf v' = true := List.isPrefixOf_iff_prefix.mpr hpv'
  rw [hpre] at this
  simp only [Bool.not_true, Bool.false_or] at this
  refine ⟨?_, ?_, ?_⟩
  · intro hk; simp [hk] at this
  · intro c f hk hf; simpa [hk, hf] using this
  · intro c f hk hf; simpa [hk, hf] using this

/-- Induction from `k` upward. -/
theorem nat_le_ind {k : Nat} {P : Nat → Prop} (base : P k)
    (step : ∀ n, k ≤ n → P n → P (n + 1)) : ∀ n, k ≤ n → P n := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact base
  | succ d ih => exact step _ (Nat.le_add_right _ _) (ih (Nat.le_add_right _ _))

/-- A nonincreasing sequence of Nats is eventually constant. -/
theorem eventually_const (x : Nat → Nat) (M : Nat) (h : ∀ n, M ≤ n → x (n + 1) ≤ x n) :
    ∃ N, M ≤ N ∧ ∀ n, N ≤ n → x n = x N := by
  have hle : ∀ N n, M ≤ N → N ≤ n → x n ≤ x N := by
    intro N n hN hn
    exact nat_le_ind (P := fun n => x n ≤ x N) (Nat.le_refl _)
      (fun n hn ih => Nat.le_trans (h n (Nat.le_trans hN hn)) ih) n hn
  have key : ∀ r N, M ≤ N → x N = r → ∃ N', M ≤ N' ∧ ∀ n, N' ≤ n → x n = x N' := by
    intro r
    induction r using Nat.strongRecOn with
    | _ r ih =>
      intro N hN hr
      by_cases hc : ∀ n, N ≤ n → x n = x N
      · exact ⟨N, hN, hc⟩
      · have : ∃ n, N ≤ n ∧ x n ≠ x N := by
          refine Classical.byContradiction fun hh => ?_
          exact hc fun n hn => by
            refine Classical.byContradiction fun h' => ?_
            exact hh ⟨n, hn, h'⟩
        obtain ⟨n, hn, hne⟩ := this
        have := hle N n hN hn
        exact ih (x n) (by omega) n (by omega) rfl
  exact key _ M (Nat.le_refl _) rfl

/-- The heart of the certificate: no fair run stays forever on ranked
states. `V n` is the rank vector at position `n` (for `n ≥ k`), the
hypotheses are what `certStateOk` and `certEdgeOk` give along the run. -/
theorem no_stay {ρ : Run σ ι} (hfair : m.Fair ρ) {kd : List Nat → Option CertKind}
    (V : Nat → List Nat) (k : Nat)
    (hne : ∀ n, k ≤ n → V n ≠ [])
    (hlen : ∀ n, k ≤ n → (V n).length ≤ m.strong.length + 1)
    (hprop : ∀ n, k ≤ n → ∀ p, p ≠ [] → p <+: V n → p ≠ V n → ∃ c, kd p = some (.sf c))
    (hleaf : ∀ n, k ≤ n → kd (V n) = some .trivial ∨
      (∃ c f, kd (V n) = some (.wf c) ∧ m.fair[c]? = some f ∧ m.classEnabled f (ρ.st n) = true) ∨
      (∃ c f, kd (V n) = some (.sf c) ∧ m.strong[c]? = some f ∧ m.classEnabled f (ρ.st n) = true))
    (hstep : ∀ n, k ≤ n → ∃ i, ρ.inp n = some i ∧ divOk (V n) (V (n + 1)) = true ∧
      ∀ p, p ≠ [] → p <+: V n → p <+: V (n + 1) →
        (kd p ≠ some .trivial) ∧
        (∀ c f, kd p = some (.wf c) → m.fair[c]? = some f → f.member i = false) ∧
        (∀ c f, kd p = some (.sf c) → m.strong[c]? = some f → f.member i = false)) :
    False := by
  have key : ∀ i : Nat, ∃ p N, p.length = i ∧ k ≤ N ∧ ∀ n, N ≤ n → p <+: V n := by
    intro i
    induction i with
    | zero => exact ⟨[], k, rfl, (Nat.le_refl _), fun n _ => List.nil_prefix⟩
    | succ i ih =>
      obtain ⟨p, N, hp, hN, hpre⟩ := ih
      by_cases hA : ∃ M, N ≤ M ∧ ∀ n, M ≤ n → V n ≠ p
      · obtain ⟨M, hM, hMne⟩ := hA
        have hdec : ∀ n, M ≤ n → ∃ x rest, V n = p ++ x :: rest := by
          intro n hn
          obtain ⟨t, ht⟩ := hpre n (by omega)
          cases t with
          | nil => exact absurd (by simpa using ht.symm) (hMne n hn)
          | cons x rest => exact ⟨x, rest, ht.symm⟩
        have hdec' : ∀ n, ∃ a : Nat × List Nat, M ≤ n → V n = p ++ a.1 :: a.2 := by
          intro n
          by_cases hn : M ≤ n
          · obtain ⟨x, r, h⟩ := hdec n hn
            exact ⟨(x, r), fun _ => h⟩
          · exact ⟨(0, []), fun h => absurd h hn⟩
        obtain ⟨fa, hfa⟩ := Classical.axiomOfChoice hdec'
        let x : Nat → Nat := fun n => (fa n).1
        let rest : Nat → List Nat := fun n => (fa n).2
        have hxr : ∀ n, M ≤ n → V n = p ++ x n :: rest n := fun n hn => hfa n hn
        have hmono : ∀ n, M ≤ n → x (n + 1) ≤ x n := by
          intro n hn
          obtain ⟨i0, _, hd, _⟩ := hstep n (by omega)
          rw [hxr n hn, hxr (n + 1) (by omega), divOk_append] at hd
          by_cases hxy : x n = x (n + 1)
          · omega
          · have : (x n == x (n + 1)) = false := by simpa using hxy
            simp [divOk, this] at hd
            omega
        obtain ⟨N', hN', hconst⟩ := eventually_const x M hmono
        refine ⟨p ++ [x N'], N', by simp [hp], by omega, fun n hn => ?_⟩
        refine ⟨rest n, ?_⟩
        rw [hxr n (by omega), hconst n hn]
        simp
      · exfalso
        have hB : ∀ M, N ≤ M → ∃ n, M ≤ n ∧ V n = p := by
          intro M hM
          refine Classical.byContradiction fun hc => ?_
          exact hA ⟨M, hM, fun n hn hv => hc ⟨n, hn, hv⟩⟩
        obtain ⟨n1, hn1, hV1⟩ := hB N (Nat.le_refl _)
        have hpne : p ≠ [] := fun h => hne n1 (by omega) (hV1.trans h)
        have hleaf1 := hleaf n1 (by omega)
        rw [hV1] at hleaf1
        have hself : ∀ n, N ≤ n → V n = p → p <+: V n := fun n _ hv => hv ▸ List.prefix_refl _
        rcases hleaf1 with ht | ⟨c, f, hk, hf, he⟩ | ⟨c, f, hk, hf, he⟩
        · obtain ⟨i0, _, _, hprops⟩ := hstep n1 (by omega)
          exact (hprops p hpne (hself n1 hn1 hV1) (hpre (n1 + 1) (by omega))).1 ht
        · -- a weak leaf: every position is at the node, the class enabled throughout
          have hall : ∀ n, N ≤ n → V n = p := by
            intro n hn
            refine Classical.byContradiction fun hne' => ?_
            obtain ⟨c', hc'⟩ := hprop n (by omega) p hpne (hpre n hn) (fun h => hne' h.symm)
            rw [hk] at hc'; cases hc'
          have hen : ∀ n, N ≤ n → m.classEnabled f (ρ.st n) = true := by
            intro n hn
            rcases hleaf n (by omega) with h1 | ⟨c', f', hk', hf', he'⟩ | ⟨c', f', hk', hf', he'⟩
            · rw [hall n hn, hk] at h1; cases h1
            · rw [hall n hn, hk] at hk'
              cases hk'
              rw [hf] at hf'; cases hf'; exact he'
            · rw [hall n hn, hk] at hk'; cases hk'
          obtain ⟨n, hn, i0, hinp, hmem⟩ :=
            hfair.1 f (List.mem_of_getElem? hf) ⟨N, hen⟩ N
          obtain ⟨i1, hi1, _, hprops⟩ := hstep n (by omega)
          have : i1 = i0 := by rw [hinp] at hi1; exact (Option.some.inj hi1).symm
          subst this
          have := (hprops p hpne (hall n hn ▸ List.prefix_refl _) (hpre (n + 1) (by omega))).2.1 c f hk hf
          rw [hmem] at this; cases this
        · -- a strong node: the class is enabled at the cut-off states, infinitely often
          have hinf : ∀ M, ∃ n, M ≤ n ∧ m.classEnabled f (ρ.st n) = true := by
            intro M
            obtain ⟨n, hn, hvn⟩ := hB (max M N) (by omega)
            refine ⟨n, by omega, ?_⟩
            rcases hleaf n (by omega) with h1 | ⟨c', f', hk', hf', he'⟩ | ⟨c', f', hk', hf', he'⟩
            · rw [hvn, hk] at h1; cases h1
            · rw [hvn, hk] at hk'; cases hk'
            · rw [hvn, hk] at hk'
              cases hk'
              rw [hf] at hf'; cases hf'; exact he'
          obtain ⟨n, hn, i0, hinp, hmem⟩ :=
            hfair.2 f (List.mem_of_getElem? hf) hinf N
          obtain ⟨i1, hi1, _, hprops⟩ := hstep n (by omega)
          have : i1 = i0 := by rw [hinp] at hi1; exact (Option.some.inj hi1).symm
          subst this
          have := (hprops p hpne (hpre n hn) (hpre (n + 1) (by omega))).2.2 c f hk hf
          rw [hmem] at this; cases this
  obtain ⟨p, N, hp, hN, hpre⟩ := key (m.strong.length + 2)
  have h1 := (hpre N (Nat.le_refl _)).length_le
  have h2 := hlen N hN
  omega

/-- Soundness of the certificate check. If `visited` passes the safety
certificate and the liveness certificate check (with rank lookup `rk`, node
kinds `kd`, ranked states `ws`) accepts, then every fair run of the bounded
model satisfies `l`: `◇goal` from `init`, or `□(trigger → ◇goal)`. -/
theorem live_sound [BEq σ] [LawfulBEq σ] {visited : List σ}
    (hv : m.checkCertificate visited = true) {rk : σ → Option (List Nat)}
    {kd : List Nat → Option CertKind} {ws : List σ} {l : Liveness σ}
    (hrk : ∀ s, (rk s).isSome = true → s ∈ ws)
    (h : m.checkLiveCertWith rk kd ws visited l = true) :
    ∀ ρ : Run σ ι, m.IsRun ρ → m.Fair ρ → Holds l ρ := by
  intro ρ hrun hfair k htrig
  refine Classical.byContradiction fun hno => ?_
  have hgoal : ∀ j, k ≤ j → l.goal (ρ.st j) = false := by
    intro j hj
    cases hg : l.goal (ρ.st j)
    · rfl
    · exact absurd ⟨j, hj, hg⟩ hno
  unfold checkLiveCertWith at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hws, htr⟩ := h
  have hmem : ∀ n, ρ.st n ∈ visited := fun n =>
    (m.checkCertificate_sound hv (IsRun.reachable m hrun n)).1
  -- the trigger state is ranked
  have hk0 : (rk (ρ.st k)).isSome = true := by
    unfold certTrigOk at htr
    unfold Trig at htrig
    cases hl : l.trigger with
    | none =>
      rw [hl] at htr htrig
      simp only at htrig htr
      subst htrig
      have hg := hgoal 0 (Nat.le_refl _)
      rw [hrun.1] at hg ⊢
      rw [hg] at htr
      simpa using htr
    | some f =>
      rw [hl] at htr htrig
      simp only at htrig
      have := List.all_eq_true.mp htr (ρ.st k) (hmem k)
      rw [hgoal k (Nat.le_refl _), htrig] at this
      simpa using this
  -- along the run, the ranks and the edges
  have hedge : ∀ n, k ≤ n → (rk (ρ.st n)).isSome = true →
      ∃ i, ρ.inp n = some i ∧ i ∈ m.inputs ∧ ∃ v v', rk (ρ.st n) = some v ∧
        rk (ρ.st (n + 1)) = some v' ∧ m.certStateOk kd (ρ.st n) v = true ∧
        m.certEdgeOk kd i v v' = true := by
    intro n hn hs
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hs
    have hw := List.all_eq_true.mp hws (ρ.st n) (hrk _ hs)
    rw [hv'] at hw
    simp only [Bool.and_eq_true] at hw
    obtain ⟨hst, hed⟩ := hw
    obtain ⟨_, _, ⟨i0, hi0, hi0s⟩, _, _⟩ := m.certStateOk_spec hst
    have hstp := hrun.2 n
    cases ha : ρ.inp n with
    | none =>
      rw [ha] at hstp
      simp only [StepAt] at hstp
      have := hstp.1 i0 hi0
      rw [this] at hi0s; simp at hi0s
    | some i =>
      rw [ha] at hstp
      simp only [StepAt] at hstp
      obtain ⟨hi, hst'⟩ := hstp
      have he := List.all_eq_true.mp hed i hi
      rw [hst'] at he
      simp only [Bool.or_eq_true] at he
      rcases he with hg | he
      · have := hgoal (n + 1) (by omega); rw [this] at hg; cases hg
      · cases hr' : rk (ρ.st (n + 1)) with
        | none => rw [hr'] at he; simp at he
        | some v' => rw [hr'] at he; exact ⟨i, rfl, hi, v, v', hv', rfl, hst, he⟩
  have hrank : ∀ n, k ≤ n → (rk (ρ.st n)).isSome = true := by
    intro n hn
    refine nat_le_ind (P := fun n => (rk (ρ.st n)).isSome = true) hk0 ?_ n hn
    intro n hn ih
    obtain ⟨_, _, _, v, v', _, hr', _, _⟩ := hedge n hn ih
    rw [hr']; rfl
  let V : Nat → List Nat := fun n => (rk (ρ.st n)).getD []
  have hV : ∀ n, k ≤ n → rk (ρ.st n) = some (V n) := by
    intro n hn
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp (hrank n hn)
    simp [V, hv']
  refine m.no_stay hfair (kd := kd) V k ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨i, _, _, v, v', h1, _, hs, _⟩ := hedge n hn (hrank n hn)
    have := hV n hn
    rw [h1] at this; cases this
    exact (m.certStateOk_spec hs).1
  · intro n hn
    obtain ⟨i, _, _, v, v', h1, _, hs, _⟩ := hedge n hn (hrank n hn)
    have := hV n hn
    rw [h1] at this; cases this
    exact (m.certStateOk_spec hs).2.1
  · intro n hn
    obtain ⟨i, _, _, v, v', h1, _, hs, _⟩ := hedge n hn (hrank n hn)
    have := hV n hn
    rw [h1] at this; cases this
    exact (m.certStateOk_spec hs).2.2.2.1
  · intro n hn
    obtain ⟨i, _, _, v, v', h1, _, hs, _⟩ := hedge n hn (hrank n hn)
    have := hV n hn
    rw [h1] at this; cases this
    exact (m.certStateOk_spec hs).2.2.2.2
  · intro n hn
    obtain ⟨i, hinp, _, v, v', h1, h2, _, he⟩ := hedge n hn (hrank n hn)
    have e1 := hV n hn
    have e2 := hV (n + 1) (by omega)
    rw [h1] at e1; rw [h2] at e2; cases e1; cases e2
    obtain ⟨hd, hp⟩ := m.certEdgeOk_spec he
    exact ⟨i, hinp, hd, hp⟩


end Machine

end Leanto
