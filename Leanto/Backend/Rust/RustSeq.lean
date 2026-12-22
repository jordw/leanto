import Leanto.Backend.Rust.RustSame
import Leanto.Backend.Rust.RustFrame
/-!
# Statements one after another

What `after` and `andThen` (RustTree.lean) write does what their parts do, in order.
-/
namespace Leanto.Backend.Rust.Tree
open Read (RE St B Pat blockLike)
open Model

variable {M : Module} {σ σ1 : Model.Env} {Q : Ctl → Prop}

/-- Runs a body, without leaving it. -/
def runB (n : Nat) (M : Module) (σ : Model.Env) : B → Option Ctl | .mk ss e => stmts n M σ ss e
/-- `b` ends, with what `Q` says. -/
def Runs (M : Module) (σ : Model.Env) (b : B) (Q : Ctl → Prop) : Prop := ∃ r, Gives (runB · M σ b) r ∧ Q r
def RunsE (M : Module) (σ : Model.Env) (e : RE) (Q : Ctl → Prop) : Prop := ∃ r, Gives (eval · M σ e) r ∧ Q r
theorem Runs.imp {b Q'} (h : Runs M σ b Q) (hq : ∀ r, Q r → Q' r) : Runs M σ b Q' := let ⟨r, a, b⟩ := h; ⟨r, a, hq _ b⟩
theorem RunsE.imp {b Q'} (h : RunsE M σ b Q) (hq : ∀ r, Q r → Q' r) : RunsE M σ b Q' := let ⟨r, a, b⟩ := h; ⟨r, a, hq _ b⟩
theorem gives_stmts {ss e r} (h : ∃ n, stmts n M σ ss e = some r) : Gives (stmts · M σ ss e) r := .of (fun n => (step n).stmts M σ ss e) h
theorem gives_eval {e r} (h : ∃ n, eval n M σ e = some r) : Gives (eval · M σ e) r := .of (fun n => (step n).eval M σ e) h
theorem gives_block {e r} (h : ∃ n, Model.block n M σ e = some r) : Gives (Model.block · M σ e) r := .of (fun n => (step n).block M σ e) h
theorem fuel {α} {f : Nat → Option α} {r} (h : Gives f r) : ∃ n, f n = some r := h.imp fun n h => h n (Nat.le_refl _)

/-! ## Bodies -/

/-- As `block` writes one: what looks like a block and comes last is the value. -/
def Normal : B → Prop
  | .mk ss none => ∀ e, ss.getLast? = some (.run e) → blockLike e = false
  | .mk _ (some _) => True
theorem normal_block (ss : List St) (e : Option RE) : Normal (block ss e) := by
  cases e with
  | some e => unfold block; exact trivial
  | none =>
    unfold block; split
    · rename_i h; split
      · trivial
      · rename_i hb; intro e' h'; rw [h] at h'; cases h'; simpa using hb
    · rename_i h; intro e' h'; exact absurd h' (h _ rfl)
theorem block_some {ss e} : block ss (some e) = .mk ss (some e) := rfl
theorem block_none {ss} (h : Normal (.mk ss none)) : block ss none = .mk ss none := by
  unfold block; split
  · rename_i h'; have := h _ h'; simp [this]
  · rfl
theorem normal_empty : Normal (block []) := normal_block _ _
theorem block_nil : block [] = .mk [] none := rfl
theorem empty_eq {b} (h : isEmpty b = true) : b = .mk [] none := by unfold isEmpty at h; split at h; rfl; cases h
/-- The statements of a body, the value as one of them. -/
def flat : B → List St | .mk ss e => ss ++ (e.map St.run).toList
theorem andThen_eq {a ss e} (hn : Normal (.mk ss e)) (he : isEmpty (.mk ss e) = false) : andThen a (.mk ss e) = .mk (flat a ++ ss) e := by
  cases a with | mk ss0 e0 =>
  unfold andThen; simp only [he, Bool.false_eq_true, ite_false, flat]
  cases e with
  | some e => exact block_some
  | none =>
    refine block_none fun e' h' => hn e' ?_
    have : ss ≠ [] := by rintro rfl; simp [isEmpty] at he
    rw [List.getLast?_append] at h'
    cases hl : ss.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 hl) this
    | some x => rw [hl] at h'; exact h'
theorem normal_then {a b} (ha : Normal a) (hb : Normal b) : Normal (andThen a b) := by
  cases h : isEmpty b
  · cases b with | mk ss e => cases a with | mk ss0 e0 =>
    unfold andThen; simp only [h, Bool.false_eq_true, ite_false]; exact normal_block _ _
  · unfold andThen; simpa [h] using ha
theorem normal_after {s b} (hb : Normal b) : Normal (after s b) := normal_then (normal_block _ _) hb

/-! ## One after the other -/

/-- What comes of `b` after `r`. -/
def Then (M : Module) (ss : List St) (e : Option RE) (r r' : Ctl) : Prop := match r with
  | .val _ σ1 => ∃ m, stmts m M σ1 ss e = some r'
  | r => r' = r
theorem seq_ok {ss2 e2 r'} : ∀ (n : Nat) (ss1 : List St) (e1 : Option RE) (σ : Model.Env) (r : Ctl), stmts n M σ ss1 e1 = some r → Then M ss2 e2 r r' →
    ∃ m, stmts m M σ (flat (.mk ss1 e1) ++ ss2) e2 = some r'
  | 0, _, _, _, _, h, _ => by simp [stmts] at h
  | n + 1, [], none, σ, r, h, ht => by simp only [stmts] at h; cases h; exact ht
  | n + 1, [], some e, σ, r, h, ht => by
    simp only [stmts] at h
    cases r with
    | val v σ1 =>
      obtain ⟨m, hm⟩ := ht
      refine ⟨max n m + 1, ?_⟩
      simp only [flat, List.nil_append, Option.map_some, Option.toList_some, List.cons_append, stmts]
      rw [eval_more (Nat.le_max_left n m) _ h]; exact stmts_more (Nat.le_max_right n m) _ hm
    | ret | cont => cases ht; exact ⟨n + 1, by simp only [flat, List.nil_append, Option.map_some, Option.toList_some, List.cons_append, stmts, h]; rfl⟩
  | n + 1, s :: ss, e1, σ, r, h, ht => by
    have up : ∀ {σ1 r0} , stmts n M σ1 ss e1 = some r0 → r0 = r → ∃ m, n ≤ m ∧ stmts m M σ1 (flat (.mk ss e1) ++ ss2) e2 = some r' := fun h e => by
      obtain ⟨m, hm⟩ := seq_ok n ss e1 _ _ h (e ▸ ht); exact ⟨max n m, Nat.le_max_left _ _, stmts_more (Nat.le_max_right n m) _ hm⟩
    show ∃ m, stmts m M σ (s :: (flat (.mk ss e1) ++ ss2)) e2 = some r'
    cases s with
    | letS x t e => cases e with
      | none => simp only [stmts] at h; obtain ⟨m, _, hm⟩ := up h rfl; exact ⟨m + 1, by simp only [stmts]; exact hm⟩
      | some e =>
        simp only [stmts] at h
        cases he : eval n M σ e with
        | none => rw [he] at h; cases h
        | some c =>
          rw [he] at h
          cases c with
          | val v σ1 =>
            simp only [next] at h
            cases hv : typed t v with
            | none => rw [hv] at h; cases h
            | some v' =>
              rw [hv] at h; obtain ⟨m, hl, hm⟩ := up h rfl
              exact ⟨m + 1, by simp only [stmts]; rw [eval_more hl _ he]; simp only [next, hv]; exact hm⟩
          | ret | cont => cases h; cases ht; exact ⟨n + 1, by simp only [stmts, he]; rfl⟩
    | letElse p e b =>
      simp only [stmts] at h
      cases he : eval n M σ e with
      | none => rw [he] at h; cases h
      | some c =>
        rw [he] at h
        cases c with
        | val v σ1 =>
          simp only [next] at h
          cases hv : Pat.run v p with
          | none => rw [hv] at h; cases h
          | some o =>
            rw [hv] at h
            cases o with
            | some new =>
              obtain ⟨m, hl, hm⟩ := up h rfl
              exact ⟨m + 1, by simp only [stmts]; rw [eval_more hl _ he]; simp only [next, hv]; exact hm⟩
            | none =>
              simp only [Option.bind] at h
              cases hb : Model.block n M σ1 b with
              | none => rw [hb] at h; cases h
              | some c =>
                rw [hb] at h
                cases c with
                | val => cases h
                | ret | cont => cases h; cases ht; exact ⟨n + 1, by simp only [stmts, he, next, hv, Option.bind, hb]⟩
        | ret | cont => cases h; cases ht; exact ⟨n + 1, by simp only [stmts, he]; rfl⟩
    | assign x e =>
      simp only [stmts] at h
      cases he : eval n M σ e with
      | none => rw [he] at h; cases h
      | some c =>
        rw [he] at h
        cases c with
        | val v σ1 =>
          simp only [next] at h
          split at h
          · rename_i hx; obtain ⟨m, hl, hm⟩ := up h rfl
            exact ⟨m + 1, by simp only [stmts]; rw [eval_more hl _ he]; simp only [next, hx, ite_true]; exact hm⟩
          · cases h
        | ret | cont => cases h; cases ht; exact ⟨n + 1, by simp only [stmts, he]; rfl⟩
    | run e =>
      simp only [stmts] at h
      cases he : eval n M σ e with
      | none => rw [he] at h; cases h
      | some c =>
        rw [he] at h
        cases c with
        | val v σ1 =>
          simp only [next] at h; obtain ⟨m, hl, hm⟩ := up h rfl
          exact ⟨m + 1, by simp only [stmts]; rw [eval_more hl _ he]; simp only [next]; exact hm⟩
        | ret | cont => cases h; cases ht; exact ⟨n + 1, by simp only [stmts, he]; rfl⟩
/-- What `b` does after the result `r`, if it is a value; when `b` is nothing, `r` is the whole's. -/
def Go' (M : Module) (b : B) (Q : Ctl → Prop) : Ctl → Prop
  | .val v σ1 => if isEmpty b then Q (.val v σ1) else Runs M σ1 b Q
  | r => Q r
theorem then_runs {a b} (hb : Normal b) (h : Runs M σ a (Go' M b Q)) : Runs M σ (andThen a b) Q := by
  obtain ⟨r, hr, hq⟩ := h
  cases he : isEmpty b
  · cases b with | mk ss e => cases a with | mk ss0 e0 =>
    rw [andThen_eq hb he]
    obtain ⟨n, hn⟩ := (fuel hr)
    cases r with
    | val v σ1 =>
      simp only [Go', he, Bool.false_eq_true, ite_false] at hq
      obtain ⟨r', h1, h2⟩ := hq
      exact ⟨r', gives_stmts (seq_ok n _ _ _ _ hn (fuel h1)), h2⟩
    | ret | cont => exact ⟨_, gives_stmts (seq_ok (r' := _) n _ _ _ _ hn rfl), hq⟩
  · refine ⟨r, by unfold andThen; simpa [he] using hr, ?_⟩
    cases r <;> simpa [Go', he] using hq

/-! ## One statement -/

/-- What `b` does after a statement that gives nothing. -/
def Next (M : Module) (b : B) (Q : Ctl → Prop) (σ1 : Model.Env) : Prop := Runs M σ1 b Q
theorem Runs.empty (h : Q (.val .unit σ)) : Runs M σ (.mk [] none) Q := ⟨_, gives_stmts ⟨1, by simp [stmts]⟩, h⟩
theorem runs_empty (h : Runs M σ (.mk [] none) Q) : Q (.val .unit σ) := by
  obtain ⟨r, hr, hq⟩ := h; obtain ⟨n, hn⟩ := (fuel hr)
  cases n with
  | zero => simp [runB, stmts] at hn
  | succ => simp only [runB, stmts] at hn; cases hn; exact hq
/-- What gives nothing, before `b`. -/
theorem go_unit {b} (h : Runs M σ1 b Q) : Go' M b Q (.val .unit σ1) := by
  unfold Go'; dsimp only; split
  · rename_i he; rw [empty_eq he] at h; exact runs_empty h
  · exact h
theorem Runs.gives {e} (h : RunsE M σ e Q) : Runs M σ (gives e) Q := by
  obtain ⟨r, hr, hq⟩ := h; obtain ⟨n, hn⟩ := (fuel hr)
  exact ⟨r, gives_stmts ⟨n + 1, by simp only [stmts]; exact hn⟩, hq⟩
theorem runs_one {s r} (h : ∃ n, stmts n M σ [s] none = some r) (hl : ∀ e, s = .run e → blockLike e = false) (hq : Q r) : Runs M σ (block [s]) Q := by
  rw [block_none (by intro e he; simp at he; exact hl e he)]; exact ⟨r, gives_stmts h, hq⟩
theorem after_let {y x v b} (hb : Normal b) (h : Evals M σ x v) (hr : Runs M ((y, v) :: σ) b Q) : Runs M σ (after (.letS y [] (some x)) b) Q := by
  obtain ⟨n, h⟩ := h
  refine then_runs hb (runs_one (r := .val .unit ((y, v) :: σ)) ⟨n + 2, ?_⟩ nofun (go_unit hr))
  have h := h (n + 1) (by omega); dsimp only at h
  simp only [stmts]; rw [h]; cases v <;> simp [next, typed]
theorem after_decl {y b} (hb : Normal b) (hr : Runs M ((y, .unit) :: σ) b Q) : Runs M σ (after (.letS y [] none) b) Q :=
  then_runs hb (runs_one (r := .val .unit ((y, .unit) :: σ)) ⟨2, by simp only [stmts]⟩ nofun (go_unit hr))
theorem after_assign {y x v b} (hb : Normal b) (h : Evals M σ x v) (hy : (σ.lookup y).isSome) (hr : Runs M (Model.set σ y v) b Q) :
    Runs M σ (after (.assign y x) b) Q := by
  obtain ⟨n, h⟩ := h
  refine then_runs hb (runs_one (r := .val .unit (Model.set σ y v)) ⟨n + 2, ?_⟩ nofun (go_unit hr))
  have h := h (n + 1) (by omega); dsimp only at h
  simp only [stmts]; rw [h]; simp only [next, hy, ite_true]
theorem after_run {x b} (hb : Normal b) (hx : blockLike x = true) (h : RunsE M σ x (Go' M b Q)) : Runs M σ (after (.run x) b) Q := by
  refine then_runs hb ?_
  rw [show block [St.run x] = gives x by simp [block, hx, Tree.gives]]; exact .gives h
/-- `let … else`, of a value that the pattern fits. -/
theorem after_else {p x e v new b} (hb : Normal b) (h : Evals M σ x v) (hp : Pat.run v p = some (some new)) (hr : Runs M (new ++ σ) b Q) :
    Runs M σ (after (.letElse p x e) b) Q := by
  obtain ⟨n, h⟩ := h
  refine then_runs hb (runs_one (r := .val .unit (new ++ σ)) ⟨n + 2, ?_⟩ nofun (go_unit hr))
  have h := h (n + 1) (by omega); dsimp only at h
  simp only [stmts]; rw [h]; simp only [next, hp, Option.bind]
/-- One that it doesn't fit: the other statements return, or start the next round. -/
theorem after_leaves {p x e v b} (hb : Normal b) (h : Evals M σ x v) (hp : Pat.run v p = some none)
    (hr : Runs M σ e fun r => (∀ v σ1, r ≠ .val v σ1) ∧ Q (r.leave σ)) : Runs M σ (after (.letElse p x e) b) Q := by
  obtain ⟨n, h⟩ := h
  obtain ⟨r, hr, hv, hq⟩ := hr
  obtain ⟨m, hm⟩ := (fuel hr)
  cases e with | mk ss e =>
  have h1 := h (max n m + 1) (by omega); dsimp only at h1
  have h2 : Model.block (max n m + 1) M σ (.mk ss e) = some (r.leave σ) := by
    simp only [Model.block]; rw [stmts_more (Nat.le_max_right n m) _ hm]; rfl
  refine then_runs hb (runs_one (r := r.leave σ) ⟨max n m + 2, ?_⟩ nofun ?_)
  · simp only [stmts]; rw [h1]; simp only [next, hp, Option.bind, h2]
    cases r with | val => exact absurd rfl (hv _ _) | ret | cont => rfl
  · cases r with | val => exact absurd rfl (hv _ _) | ret | cont => exact hq

/-! ## Blocks as expressions -/

theorem block_runs {b} (h : Runs M σ b fun r => Q (r.leave σ)) : ∃ r, Gives (Model.block · M σ b) r ∧ Q r := by
  obtain ⟨r, hr, hq⟩ := h; obtain ⟨n, hn⟩ := (fuel hr)
  cases b with | mk ss e =>
  exact ⟨r.leave σ, gives_block ⟨n + 1, by simp only [Model.block]; rw [show stmts n M σ ss e = some r from hn]; rfl⟩, hq⟩
/-- The other branch, or nothing. -/
def RunsO (M : Module) (σ : Model.Env) (b : Option B) (Q : Ctl → Prop) : Prop := match b with
  | some b => Runs M σ b fun r => Q (r.leave σ) | none => Q (.val .unit σ)
theorem else_runs {b} (h : Runs M σ b fun r => Q (r.leave σ)) : RunsO M σ (orElse b) Q := by
  unfold orElse; split
  · rename_i he; rw [empty_eq he] at h
    have := runs_empty h; simpa [RunsO, Ctl.leave, Model.pop] using this
  · exact h
theorem if_runs {q a b t} (hq : Evals M σ q (.bool t)) (ha : t = true → Runs M σ a fun r => Q (r.leave σ)) (hb : t = false → RunsO M σ b Q) :
    RunsE M σ (.ifE q a b) Q := by
  obtain ⟨n, hn⟩ := hq
  have hn := hn n (Nat.le_refl _); dsimp only at hn
  cases t with
  | true =>
    obtain ⟨r, hr, hq⟩ := block_runs (ha rfl); obtain ⟨m, hm⟩ := (fuel hr)
    exact ⟨r, gives_eval ⟨max n m + 1, by simp only [eval]; rw [eval_more (Nat.le_max_left n m) _ hn]; exact block_more (Nat.le_max_right n m) _ hm⟩, hq⟩
  | false =>
    have hb := hb rfl
    cases b with
    | none => exact ⟨_, gives_eval ⟨n + 1, by simp only [eval]; rw [hn]; rfl⟩, hb⟩
    | some b =>
      obtain ⟨r, hr, hq⟩ := block_runs hb; obtain ⟨m, hm⟩ := (fuel hr)
      exact ⟨r, gives_eval ⟨max n m + 1, by simp only [eval]; rw [eval_more (Nat.le_max_left n m) _ hn]; exact block_more (Nat.le_max_right n m) _ hm⟩, hq⟩
theorem leave_leave {new : Model.Env} {r : Ctl} : (r.leave (new ++ σ)).leave σ = r.leave σ := by
  cases r <;> simp only [Ctl.leave, pop_pop]
theorem ifLet_runs {p x a b v o} (hx : Evals M σ x v) (hp : Pat.run v p = some o) (ha : ∀ new, o = some new → Runs M (new ++ σ) a fun r => Q (r.leave σ))
    (hb : o = none → RunsO M σ b Q) : RunsE M σ (.ifLet p x a b) Q := by
  obtain ⟨n, hn⟩ := hx
  have hn := hn n (Nat.le_refl _); dsimp only at hn
  cases o with
  | some new =>
    obtain ⟨r, hr, hq⟩ := block_runs (Q := fun r => Q (r.leave σ)) ((ha _ rfl).imp fun r h => by rw [leave_leave]; exact h)
    obtain ⟨m, hm⟩ := (fuel hr)
    exact ⟨_, gives_eval ⟨max n m + 1, by
      simp only [eval]; rw [eval_more (Nat.le_max_left n m) _ hn]; simp only [next, hp, Option.bind]
      rw [block_more (Nat.le_max_right n m) _ hm]; rfl⟩, hq⟩
  | none =>
    have hb := hb rfl
    cases b with
    | none => exact ⟨_, gives_eval ⟨n + 1, by simp only [eval]; rw [hn]; simp only [next, hp, Option.bind]⟩, hb⟩
    | some b =>
      obtain ⟨r, hr, hq⟩ := block_runs hb; obtain ⟨m, hm⟩ := (fuel hr)
      exact ⟨r, gives_eval ⟨max n m + 1, by
        simp only [eval]; rw [eval_more (Nat.le_max_left n m) _ hn]; simp only [next, hp, Option.bind]
        exact block_more (Nat.le_max_right n m) _ hm⟩, hq⟩
theorem match_runs {x as v new e} (hx : Evals M σ x v) (ha : armOf v as = some (new, e)) (h : RunsE M (new ++ σ) e fun r => Q (r.leave σ)) :
    RunsE M σ (.matchE x as) Q := by
  obtain ⟨n, hn⟩ := hx
  have hn := hn n (Nat.le_refl _); dsimp only at hn
  obtain ⟨r, hr, hq⟩ := h; obtain ⟨m, hm⟩ := (fuel hr)
  exact ⟨_, gives_eval ⟨max n m + 1, by
    simp only [eval]; rw [eval_more (Nat.le_max_left n m) _ hn]; simp only [next, ha, Option.bind]
    rw [eval_more (Nat.le_max_right n m) _ hm]; rfl⟩, hq⟩
theorem blockE_runs {b} (h : Runs M σ b fun r => Q (r.leave σ)) : RunsE M σ (.block b) Q := by
  obtain ⟨r, hr, hq⟩ := block_runs h; obtain ⟨m, hm⟩ := (fuel hr)
  exact ⟨r, gives_eval ⟨m + 1, by simp only [eval]; exact hm⟩, hq⟩
theorem evals_runs {x v} (h : Evals M σ x v) (hq : Q (.val v σ)) : RunsE M σ x Q := ⟨_, h, hq⟩
theorem ret_runs {x v} (h : Evals M σ x v) (hq : Q (.ret v)) : RunsE M σ (.ret x) Q := by
  obtain ⟨n, h⟩ := h
  exact ⟨_, gives_eval ⟨n + 1, by have h := h n (Nat.le_refl _); dsimp only at h; simp only [eval]; rw [h]; rfl⟩, hq⟩

end Leanto.Backend.Rust.Tree
