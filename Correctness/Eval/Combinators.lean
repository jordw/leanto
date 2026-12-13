import Correctness.Eval.Monad

/-!
# Fuel monotonicity: combinators

`GoodAt F n` is `Good` restricted to first indices `≤ n`: the statement the
induction over the depth index proves, one level at a time. The lemmas here
are the monad's shapes (bind, try/catch rethrowing, `mapM`, `foldlM`), the
depth-zero base, and the successor step `GoodAt B n → GoodAt F (n+1)` for a
family whose depth `j+1` is the body `B j`.
-/

namespace Correctness.Eval

open Leanto.IR Leanto.IR.Eval

/-- `Good` up to first index `n`. -/
def GoodAt {α : Type} (F : Nat → EvalM α) (n : Nat) : Prop :=
  ∀ d d' (p : Program) (s : EvalState) (k : Nat), d ≤ n → d ≤ d' → NF (runM (F d) p s) →
    runM (F d') p (shiftS s k) = shiftR (runM (F d) p s) k

/-- A depth-free action: fuel-shift equivariant. -/
def Equiv {α : Type} (c : EvalM α) : Prop :=
  ∀ (p : Program) (s : EvalState) (k : Nat), NF (runM c p s) →
    runM c p (shiftS s k) = shiftR (runM c p s) k

theorem goodAt_const {α : Type} {c : EvalM α} (h : Equiv c) (n : Nat) : GoodAt (fun _ => c) n :=
  fun _ _ p s k _ _ hNF => h p s k hNF

theorem equiv_pure {α : Type} (a : α) : Equiv (pure a : EvalM α) := by
  intro p s k _
  rfl

theorem equiv_throw {α : Type} (e : Fault) : Equiv (throw e : EvalM α) := by
  intro p s k _
  rfl

/-- A fuel-fault result is not fuel-free. -/
theorem not_nf_of_fuel {α : Type} {c : EvalM α} {p : Program} {s : EvalState} {e : Fault}
    (h : runM c p s = .error e) (hf : IsFuelFault e) : ¬ NF (runM c p s) := by
  intro hn
  exact hn e h hf

theorem runM_get (p : Program) (s : EvalState) : runM (get : EvalM EvalState) p s = .ok (s, s) := rfl

theorem runM_set (p : Program) (s t : EvalState) : runM (set t : EvalM PUnit) p s = .ok (⟨⟩, t) := rfl

/-- What `tick` does from a state: the fault when there is no fuel, else one unit spent. -/
theorem runM_tick_zero (p : Program) (s : EvalState) (h : s.fuel = 0) :
    runM tick p s = .error { kind := .failed, msg := "fuel exhausted (a non-terminating evaluation, or a budget too small)" } := by
  unfold tick
  rw [runM_bind_ok get _ p s s s (runM_get p s)]
  simp only [h, beq_self_eq_true, ite_true]
  rw [runM_bind_error (failWith _) _ p s _ rfl]

theorem runM_tick_succ (p : Program) (s : EvalState) (h : s.fuel ≠ 0) :
    runM tick p s = .ok ((), { s with fuel := s.fuel - 1 }) := by
  unfold tick
  rw [runM_bind_ok get _ p s s s (runM_get p s)]
  have hb : (s.fuel == 0) = false := by simpa using h
  simp only [hb, Bool.false_eq_true, ite_false]
  exact runM_set p s _

/-- `tick` is fuel-shift equivariant: it spends one unit when there is one. -/
theorem equiv_tick : Equiv tick := by
  intro p s k hNF
  by_cases h : s.fuel = 0
  · exact absurd (runM_tick_zero p s h ▸ hNF) (fun hn => hn _ rfl (by simp [IsFuelFault]))
  · rw [runM_tick_succ p s h, runM_tick_succ p (shiftS s k) (by simp [shiftS]; omega)]
    simp only [shiftR, shiftS]
    congr 1
    ext <;> simp <;> omega

/-- A bind of two `GoodAt` families is `GoodAt`: the first's result decides the
second's run, and both shift by the same fuel. -/
theorem goodAt_bind {α β : Type} {M : Nat → EvalM α} {G : Nat → α → EvalM β} {n : Nat}
    (hM : GoodAt M n) (hG : ∀ a, GoodAt (fun d => G d a) n) :
    GoodAt (fun d => M d >>= G d) n := by
  intro d d' p s k hdn hdd hNF
  have hNFm : NF (runM (M d) p s) := fun e he =>
    hNF e (runM_bind_error (M d) (G d) p s e he)
  show runM (M d' >>= G d') p (shiftS s k) = shiftR (runM (M d >>= G d) p s) k
  cases hr : runM (M d) p s with
  | error e =>
    have h1 := hM d d' p s k hdn hdd hNFm
    rw [hr] at h1
    simp only [shiftR] at h1
    rw [runM_bind_error (M d') (G d') p _ e h1, runM_bind_error (M d) (G d) p s e hr]
    rfl
  | ok r =>
    obtain ⟨a, s1⟩ := r
    have h1 := hM d d' p s k hdn hdd hNFm
    rw [hr] at h1
    simp only [shiftR] at h1
    have hNFg : NF (runM (G d a) p s1) := fun e he =>
      hNF e (by rw [runM_bind_ok (M d) (G d) p s a s1 hr]; exact he)
    have h2 := hG a d d' p s1 k hdn hdd hNFg
    rw [runM_bind_ok (M d') (G d') p _ a _ h1, runM_bind_ok (M d) (G d) p s a s1 hr]
    exact h2

/-- Going from depth `0` and a body at `n` to `n+1`: the family `F` is
`GoodAt` whenever its depth-zero case is and its depth `j+1` case is the body `B j`. -/
theorem goodAt_succ_of {α : Type} {F B : Nat → EvalM α} {n : Nat}
    (h0 : GoodAt F 0) (hB : GoodAt B n) (hFB : ∀ j, F (j + 1) = B j) :
    GoodAt F (n + 1) := by
  intro d d' p s k hdn hdd hNF
  cases d with
  | zero => exact h0 0 d' p s k (Nat.le_refl 0) (Nat.zero_le _) hNF
  | succ j =>
    cases d' with
    | zero => omega
    | succ j' =>
      rw [hFB j] at hNF ⊢
      rw [hFB j']
      exact hB j j' p s k (by omega) (by omega) hNF

/-- `tryCatch` run: the handler runs from the original state when the body fails. -/
theorem runM_try_error {α : Type} (x : EvalM α) (h : Fault → EvalM α) (p : Program) (s : EvalState)
    (e : Fault) (hx : runM x p s = .error e) : runM (tryCatch x h) p s = runM (h e) p s := by
  unfold runM at *
  rw [show ((tryCatch x h).run p).run s = tryCatch ((x.run p).run s) (fun e => (h e |>.run p).run s) from rfl]
  rw [hx]
  rfl

theorem runM_try_ok {α : Type} (x : EvalM α) (h : Fault → EvalM α) (p : Program) (s : EvalState)
    (r : α × EvalState) (hx : runM x p s = .ok r) : runM (tryCatch x h) p s = .ok r := by
  unfold runM at *
  rw [show ((tryCatch x h).run p).run s = tryCatch ((x.run p).run s) (fun e => (h e |>.run p).run s) from rfl]
  rw [hx]
  rfl

/-- A `try` whose handler only rethrows a fault of the same kind and message
(the path is extended) is `GoodAt` when its body is. -/
theorem goodAt_try {α : Type} {X : Nat → EvalM α} {n : Nat} (hX : GoodAt X n)
    (f : Fault → Fault) (hf : ∀ e, IsFuelFault (f e) ↔ IsFuelFault e) :
    GoodAt (fun d => tryCatch (X d) (fun e => throw (f e))) n := by
  intro d d' p s k hdn hdd hNF
  cases hr : runM (X d) p s with
  | error e =>
    have hNFx : NF (runM (X d) p s) := by
      intro e' he'
      intro hfault
      have hcon := hNF (f e') (by
        rw [runM_try_error _ _ p s e' he']
        exact (by rfl : runM (throw (f e') : EvalM α) p s = .error (f e')) ▸ rfl)
      exact hcon ((hf e').mpr hfault)
    have h1 := hX d d' p s k hdn hdd hNFx
    rw [hr] at h1
    simp only [shiftR] at h1
    rw [runM_try_error _ _ p s e hr] at *
    rw [runM_try_error (X d') _ p _ e h1]
    have hs1 : runM (throw (f e) : EvalM α) p (shiftS s k) = .error (f e) := rfl
    have hs2 : runM (throw (f e) : EvalM α) p s = .error (f e) := rfl
    rw [hs1, hs2]
    rfl
  | ok r =>
    have h1 := hX d d' p s k hdn hdd (fun e he => by rw [hr] at he; cases he)
    rw [hr] at h1
    simp only [shiftR] at h1
    rw [runM_try_ok _ _ p _ (r.1, shiftS r.2 k) h1, runM_try_ok _ _ p s r hr]
    rfl

/-- A depth-free action with a `GoodAt` at depth zero is `Equiv`. -/
theorem equiv_of_goodAt {α : Type} {c : EvalM α} (h : GoodAt (fun _ => c) 0) : Equiv c :=
  fun p s k hNF => h 0 0 p s k (Nat.le_refl 0) (Nat.le_refl 0) hNF

theorem equiv_bind {α β : Type} {m : EvalM α} {g : α → EvalM β} (hm : Equiv m)
    (hg : ∀ a, Equiv (g a)) : Equiv (m >>= g) :=
  equiv_of_goodAt (goodAt_bind (M := fun _ => m) (G := fun _ a => g a)
    (goodAt_const hm 0) (fun a => goodAt_const (hg a) 0))

/-- `foldlM` of fuel-shift-equivariant steps is fuel-shift-equivariant. -/
theorem equiv_foldlM {α β : Type} (f : β → α → EvalM β) (hf : ∀ b a, Equiv (f b a)) :
    ∀ (xs : List α) (init : β), Equiv (xs.foldlM f init)
  | [], init => by
    rw [List.foldlM_nil]
    exact equiv_pure init
  | a :: xs, init => by
    rw [List.foldlM_cons]
    exact equiv_bind (hf init a) (fun b => equiv_foldlM f hf xs b)

/-- `mapM` of a `GoodAt` step is `GoodAt`. -/
theorem goodAt_mapM {X β : Type} {G : Nat → X → EvalM β} {n : Nat}
    (hG : ∀ x, GoodAt (fun d => G d x) n) : ∀ (xs : List X), GoodAt (fun d => xs.mapM (G d)) n
  | [] => by
    rw [show (fun d => ([] : List X).mapM (G d)) = fun _ => (pure [] : EvalM (List β)) from
      funext fun _ => List.mapM_nil]
    exact goodAt_const (equiv_pure []) n
  | x :: xs => by
    have ih := goodAt_mapM hG xs
    have h := goodAt_bind (M := fun d => G d x)
      (G := fun d b => (xs.mapM (G d)) >>= fun bs => pure (b :: bs))
      (hG x)
      (fun b => goodAt_bind (M := fun d => xs.mapM (G d)) (G := fun _ bs => pure (b :: bs)) ih
        (fun bs => goodAt_const (equiv_pure (b :: bs)) n))
    rw [show (fun d => (x :: xs).mapM (G d)) = fun d => (G d x >>= fun b => (xs.mapM (G d)) >>= fun bs => pure (b :: bs)) from
      funext fun d => by simp only [List.mapM_cons]]
    exact h

end Correctness.Eval
