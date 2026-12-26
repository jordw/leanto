import Leanto.Backend.Rust.RustStepProof
/-!
# Blocks, `if`, and variables that a statement gives their value

Like RustStepProof.lean, of the statements that have others in them.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Leanto.Backend.TypeScript (leaves leavesS leavesC)
open Read (RE St B Pat blockLike)
open Model
attribute [local instance] rustLang

variable [JHost] {W : W} {K : Calls} {M : Module} {S S' : List String} {c c' c0 : Cx} {ρ ρ' ρ0 ρ1 : JEnv} {σ σ' σ0 σ1 γ γ' : Model.Env}
  {t : Ty} {w : J} {v : Val} {x y : String} {Q Qi : Ctl → Prop} {b : B} {ss rest : List JS} {o o' : Out}
  {r : Rec}

/-! ## `if` -/

theorem bool_ev (hW : W.ok = true) (h : Ghost W c ρ σ γ) (hr : Good W K M r) {q x b} (hx : r c boolTy q = some x) (hf : Free (names γ) (uses · x)) (hw : DEv K ρ q (.bool b)) :
    Evals M σ x (.bool b) := by
  obtain ⟨v, a, s⟩ := ghost_ev h hr hx hf hw
  obtain ⟨b', e, rfl⟩ := same_boolTy hW s; cases e; exact a
omit [JHost] in
theorem test_like {names p x q a a'} {s : St} (h : testOf names p x q a a' = some s) : ∃ e, s = .run e ∧ blockLike e = true := by
  unfold testOf at h; split at h
  · cases h; exact ⟨_, rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, rfl, rfl⟩
omit [JHost] in
/-- What `testOf` writes does what the branch taken does. -/
theorem testOf_ok {names' p q a a' u} {e : RE} {D : List String} {x : RE} (h : testOf names' p x q a a' = some (.run e)) (hf : Free D (uses · e))
    (hx : Free D (uses · x) → Evals M σ x v) (hq : ∀ x', q = some x' → Free D (uses · x') → Evals M σ x' (.bool u)) (hp : u = false → Pat.run v p = some none)
    (ha : u = true → Free D (usesB · a) → ∃ new, Pat.run v p = some (some new) ∧ (names' = false → new = []) ∧ Runs M (new ++ σ) a fun r => Q (r.leave σ))
    (hb : u = false → Free D (usesE · a') → RunsO M σ a' Q) : RunsE M σ e Q := by
  unfold testOf at h; split at h
  · cases h
    simp only [uses] at hf
    obtain ⟨f1, f3⟩ := Free.or.1 hf; obtain ⟨f1, f2⟩ := Free.or.1 f1
    cases u with
    | true =>
      obtain ⟨new, h1, _, h2⟩ := ha rfl f2
      exact ifLet_runs (hx f1) h1 (fun _ e => by cases e; exact h2) nofun
    | false => exact ifLet_runs (hx f1) (hp rfl) nofun fun _ => hb rfl f3
  · rename_i hn
    obtain ⟨x', h1, e⟩ := Option.map_eq_some_iff.1 h; cases e
    simp only [uses] at hf
    obtain ⟨f1, f3⟩ := Free.or.1 hf; obtain ⟨f1, f2⟩ := Free.or.1 f1
    refine if_runs (hq x' h1 f1) (fun hu => ?_) fun hu => hb hu f3
    obtain ⟨new, _, h1, h2⟩ := ha hu f2
    rw [h1 (by simpa using hn)] at h2; exact h2

/-- The value whose constructor a test tells. -/
theorem tested (hr : Good W K M r) (hA : At W S c0 ρ0 σ0 c ρ σ γ) {q e n yes tt x} (hq : DEv K ρ q (.bool tt)) (h : c.test (norm c q) = some (e, n, yes))
    (hx : on r c e = some x) : ∃ w v t, DEv K ρ e w ∧ ty c e = some t ∧ Same W t w v ∧ (Free (names γ) (uses · x) → Evals M σ x v) ∧
      ∀ d, W.data t = some d → tagged d ∧ (Is d n w ↔ tt = yes) := by
  obtain ⟨w, hw, ht⟩ := test_ok hA.state (norm_means (c := c) hq) h
  simp only [on, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
  obtain ⟨t, hty, hx⟩ := hx
  obtain ⟨v, hv, sv⟩ := hr _ _ _ _ _ _ hA.state hx _ hw
  exact ⟨w, v, t, hw, hty, sv, fun hf => evals_there hf ghost_rel hv, fun d hd => ht t d v hty hd sv⟩
omit [JHost] in
theorem name_data (hs : State W c ρ σ) {e n body p} (h : naming c e n body = some p) (ht : ty c e = some t) : ∃ d, W.data t = some d := by
  simp only [naming, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ns, d, c1⟩, hn, _⟩ := h
  obtain ⟨t', _, _, _, ht', hd, _⟩ := name_eq hs hn
  rw [ht] at ht'; cases ht'; exact ⟨_, hd⟩

omit [JHost] in
theorem after_letE {y x b} (hb : Normal b) (h : RunsE M σ x fun | .val v σ1 => Runs M ((y, v) :: σ1) b Q | r => Q r) : Runs M σ (after (.letS y [] (some x)) b) Q := by
  obtain ⟨r, hr, hq⟩ := h; obtain ⟨n, hn⟩ := fuel hr
  cases r with
  | val v σ1 =>
    refine then_runs hb (runs_one (r := .val .unit ((y, v) :: σ1)) ⟨n + 2, ?_⟩ nofun (go_unit hq))
    simp only [Model.stmts]; rw [eval_more (Nat.le_succ n) _ hn]; cases v <;> simp [next, typed]
  | ret v => exact then_runs hb (runs_one (r := .ret v) ⟨n + 1, by simp only [Model.stmts]; rw [hn]; rfl⟩ nofun hq)
  | cont σ1 => exact then_runs hb (runs_one (r := .cont σ1) ⟨n + 1, by simp only [Model.stmts]; rw [hn]; rfl⟩ nofun hq)
omit [JHost] in
theorem asValue_runs {b} (h : Runs M σ b fun r => Q (r.leave σ)) : RunsE M σ (asValue b) Q := by
  unfold asValue; split
  · rename_i e
    obtain ⟨r, hr, hq⟩ := h; obtain ⟨n, hn⟩ := fuel hr
    cases n with
    | zero => simp [runB, Model.stmts] at hn
    | succ n =>
      simp only [runB, Model.stmts] at hn
      have := leave_same (hn ▸ (Model.frame n).eval M σ e)
      rw [this] at hq
      exact ⟨r, gives_eval ⟨n, hn⟩, hq⟩
  · exact blockE_runs h

end Leanto.Backend.Rust.Tree
