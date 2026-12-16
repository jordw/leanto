import Correctness.Eval.Prims

/-!
# Running the emitted program where the plain one is (link 2, the passes)

The passes that change a function's body (the self tail call loop of
Leanto/TailLoop.lean, first) leave a program `q`, the one the backends print,
beside the plain program `p` the transcription is of (link 1). The two have the
same types (`layouts`) and differ in some functions' declarations.

`Rel q p X Y`: whenever `X` run in `q` returns, the family `Y` run in `p`
returns the same value: from the same state with `c` more units of fuel (and any
`K` more on top), at every large enough depth index, ending with `m` more units
than `X` did (and the same `K`). Only runs that return are related: a run of `q`
that faults or runs out claims nothing, so the relation goes one way, from the
emitted program to the plain one, which is what the chain needs (a value the
target returns is one the plain program returns, so the Lean function's).

`RelAt q p X Y n`: `X d` is related to `Y` at every depth `d ≤ n`. It is
`GoodAt` (Correctness/Eval/Combinators.lean) for two programs: the combinators
here have the same names and shapes (`rel_bind` for `goodAt_bind`, ...), and the
primitives' arms are discharged by the same kind of tactic (Arms.lean).

A fuel-free action (`Equiv`) that does not read the functions of the program
(`PI`: it runs the same in `q` and `p`) is related to itself (`rel_const`).
-/

namespace Correctness.Passes.Rel

open Leanto.IR Leanto.IR.Eval Correctness.Eval

section
variable (q p : Program)

/-- A run of `X` in `q` that returns is a run of `Y` in `p` (see the module comment). -/
def Rel {α : Type} (X : EvalM α) (Y : Nat → EvalM α) : Prop :=
  ∀ s v s1, runM X q s = .ok (v, s1) → ∃ c m D0, ∀ K D, D0 ≤ D →
    runM (Y D) p (shiftS s (K + c)) = .ok (v, shiftS s1 (K + m))

/-- `Rel` at every depth up to `n`. -/
def RelAt {α : Type} (X Y : Nat → EvalM α) (n : Nat) : Prop :=
  ∀ d, d ≤ n → Rel q p (X d) Y

/-- An action that runs the same in both programs. -/
def PI {α : Type} (c : EvalM α) : Prop :=
  ∀ s, runM c q s = runM c p s
end

variable {q p : Program}

theorem shiftS_add' (s : EvalState) (a b : Nat) : shiftS (shiftS s a) b = shiftS s (a + b) := by
  cases s; simp only [shiftS, Nat.add_assoc]

theorem shiftS_zero' (s : EvalState) : shiftS s 0 = s := by
  cases s; rfl

/-! ## Combinators -/

theorem rel_const {α : Type} {c : EvalM α} (he : Equiv c) (hp : PI q p c) :
    Rel q p c (fun _ => c) := by
  intro s v s1 h
  refine ⟨0, 0, 0, fun K D _ => ?_⟩
  have hNF : NF (runM c q s) := fun e he' => by rw [h] at he'; cases he'
  rw [← hp]
  have := he q s K hNF
  simp only [Nat.add_zero]
  rw [this, h]
  rfl

theorem relAt_const {α : Type} {c : EvalM α} (he : Equiv c) (hp : PI q p c) (n : Nat) :
    RelAt q p (fun _ => c) (fun _ => c) n :=
  fun _ _ => rel_const he hp

theorem rel_bind {α β : Type} {X : EvalM α} {Y : Nat → EvalM α} {F : α → EvalM β}
    {G : Nat → α → EvalM β} (hX : Rel q p X Y) (hF : ∀ a, Rel q p (F a) (fun D => G D a)) :
    Rel q p (X >>= F) (fun D => Y D >>= G D) := by
  intro s v s2 h
  cases h1 : runM X q s with
  | error e => rw [runM_bind_error X F q s e h1] at h; cases h
  | ok r =>
    obtain ⟨a, s1⟩ := r
    rw [runM_bind_ok X F q s a s1 h1] at h
    obtain ⟨c1, m1, D1, hY⟩ := hX s a s1 h1
    obtain ⟨c2, m2, D2, hG⟩ := hF a s1 v s2 h
    refine ⟨c1 + c2, m1 + m2, max D1 D2, fun K D hD => ?_⟩
    have e1 := hY (K + c2) D (by omega)
    rw [show K + c2 + c1 = K + (c1 + c2) by omega] at e1
    rw [runM_bind_ok _ _ p _ a _ e1]
    have e2 := hG (K + m1) D (by omega)
    rw [show shiftS s1 (K + c2 + m1) = shiftS s1 (K + m1 + c2) by
      rw [show K + c2 + m1 = K + m1 + c2 by omega]]
    rw [e2, show K + m1 + m2 = K + (m1 + m2) by omega]

theorem relAt_bind {α β : Type} {X Y : Nat → EvalM α} {F G : Nat → α → EvalM β} {n : Nat}
    (hX : RelAt q p X Y n) (hF : ∀ a, RelAt q p (fun d => F d a) (fun d => G d a) n) :
    RelAt q p (fun d => X d >>= F d) (fun d => Y d >>= G d) n :=
  fun d hd => rel_bind (hX d hd) (fun a => hF a d hd)

/-- A family that is the same action at every depth on the `p` side. -/
theorem rel_of_eq {α : Type} {X : EvalM α} {Y Y' : Nat → EvalM α} (h : Rel q p X Y)
    (he : ∀ D, Y D = Y' D) : Rel q p X Y' := by
  have : Y = Y' := funext he
  subst this; exact h

/-- A run that faults in `q` claims nothing. -/
theorem rel_throw {α : Type} (e : Fault) (Y : Nat → EvalM α) : Rel q p (throw e) Y := by
  intro s v s1 h
  cases h

theorem relAt_throw {α : Type} (e : Fault) (n : Nat) :
    RelAt q p (fun _ => (throw e : EvalM α)) (fun _ => throw e) n :=
  fun _ _ => rel_throw e _

theorem rel_pure {α : Type} (a : α) : Rel q p (pure a) (fun _ => pure a) := by
  intro s v s1 h
  have h' : (Except.ok (a, s) : Res α) = .ok (v, s1) := h
  cases h'
  exact ⟨0, 0, 0, fun K D _ => rfl⟩

theorem relAt_pure {α : Type} (a : α) (n : Nat) :
    RelAt q p (fun _ => (pure a : EvalM α)) (fun _ => pure a) n :=
  fun _ _ => rel_pure a

theorem relAt_ite {α : Type} {c : Prop} [Decidable c] {X Y X' Y' : Nat → EvalM α} {n : Nat}
    (h1 : RelAt q p X X' n) (h2 : RelAt q p Y Y' n) :
    RelAt q p (fun j => if c then X j else Y j) (fun j => if c then X' j else Y' j) n := by
  by_cases h : c
  · simp only [h, if_true]; exact h1
  · simp only [h, if_false]; exact h2

/-- A `try` whose handler never returns (it rethrows, or fails): a run that
returns is a run of the body. -/
theorem rel_try {α : Type} {X : EvalM α} {Y : Nat → EvalM α} {h : Fault → EvalM α}
    {h' : Nat → Fault → EvalM α}
    (hX : Rel q p X Y) (hh : ∀ e s r, runM (h e) q s ≠ .ok r) :
    Rel q p (tryCatch X h) (fun D => tryCatch (Y D) (h' D)) := by
  intro s v s1 hr
  cases hx : runM X q s with
  | error e => rw [runM_try_error _ _ _ _ _ hx] at hr; exact absurd hr (hh e s _)
  | ok r =>
    rw [runM_try_ok _ _ _ _ _ hx] at hr
    obtain ⟨c, m, D0, hY⟩ := hX s v s1 (hr ▸ hx)
    exact ⟨c, m, D0, fun K D hD => runM_try_ok _ _ _ _ _ (hY K D hD)⟩

/-! ## Lists of actions -/

theorem relAt_mapM {X β : Type} {F G : Nat → X → EvalM β} {n : Nat}
    (hF : ∀ x, RelAt q p (fun d => F d x) (fun d => G d x) n) :
    ∀ (xs : List X), RelAt q p (fun d => xs.mapM (F d)) (fun d => xs.mapM (G d)) n
  | [] => by
    simp only [List.mapM_nil]
    exact relAt_pure [] n
  | x :: xs => by
    simp only [List.mapM_cons]
    exact relAt_bind (hF x) (fun b => relAt_bind (relAt_mapM hF xs) (fun bs => relAt_pure _ n))

theorem relAt_foldlM {α β : Type} {F G : Nat → β → α → EvalM β} {n : Nat}
    (hF : ∀ b a, RelAt q p (fun j => F j b a) (fun j => G j b a) n) :
    ∀ (xs : List α) (init : β), RelAt q p (fun j => xs.foldlM (F j) init) (fun j => xs.foldlM (G j) init) n
  | [], init => by
    simp only [List.foldlM_nil]
    exact relAt_pure init n
  | a :: xs, init => by
    simp only [List.foldlM_cons]
    exact relAt_bind (hF init a) (fun b => relAt_foldlM hF xs b)

theorem relAt_foldrM {α β : Type} {F G : Nat → α → β → EvalM β} {n : Nat}
    (hF : ∀ a b, RelAt q p (fun j => F j a b) (fun j => G j a b) n) :
    ∀ (xs : List α) (init : β), RelAt q p (fun j => xs.foldrM (F j) init) (fun j => xs.foldrM (G j) init) n
  | [], init => by
    simp only [List.foldrM_nil]
    exact relAt_pure init n
  | a :: xs, init => by
    simp only [List.foldrM_cons]
    exact relAt_bind (relAt_foldrM hF xs init) (fun b => hF a b)

theorem relAt_forIn_list {α β : Type} {F G : Nat → α → β → EvalM (ForInStep β)} {n : Nat}
    (hF : ∀ a b, RelAt q p (fun j => F j a b) (fun j => G j a b) n) :
    ∀ (xs : List α) (init : β), RelAt q p (fun j => forIn xs init (F j)) (fun j => forIn xs init (G j)) n
  | [], init => by
    simp only [List.forIn_nil]
    exact relAt_pure init n
  | a :: xs, init => by
    simp only [List.forIn_cons]
    refine relAt_bind (hF a init) (fun st => ?_)
    cases st with
    | done b => exact relAt_pure b n
    | yield b => exact relAt_forIn_list hF xs b

end Correctness.Passes.Rel
