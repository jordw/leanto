import Leanto.Backend.Rust.BodySwitch
import Leanto.Backend.Flow.BodyFn
/-!
# Functions do what the proved tree's do

A function's parameters, its loop, and the calls of a file's functions to each other: `call_ok`.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Code (RE St B Pat blockLike)
open Model
attribute [local instance] rustLang

/-- What a file is written with, before the first name of a function. -/
abbrev Base (W : Tree.W) (c : Cx) : Prop := Typed.Base rustStateSpec W c

/-- The body of a function that gives a `T`, or some statements of it. -/
def write (n : Nat) (T : Ty) : Body.GoOf (List (String × String)) code := Body.sts T ex (Body.branches (fun _ => splits) ex Body.nothing) n
/-- A function of type `ts → r`. -/
def fn (fuel : Nat) (c : Cx) (name : String) (f : JFn) (ts : List Ty) (r : Ty) : Option Code.Fn :=
  (Body.fnBody (write fuel r) c f ts).map fun (ps, b) => ⟨name, ps, f.loop, b⟩

variable [JHost] {W : W} {K : Calls} {M : Module} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {w : J}

/-- What a function's body gives, as `call` runs it. -/
def runFn (n : Nat) (M : Module) (lp : Bool) (σ : Model.Env) (b : B) : Option Val :=
  if lp then loop n M σ b else match Model.block n M σ b with | some (.val v _) | some (.ret v) => some v | _ => none

omit [JHost] in
theorem told {r : Ctl} : (∀ {v}, asTold r = .ret v → r = .ret v) ∧ (∀ {σ}, asTold r = .cont σ → r = .cont σ) ∧ ∀ {v σ}, asTold r = .val v σ → r = .val v σ := by
  cases r <;> simp [asTold]
/-- **What `write` writes for statements does what they do.** -/
theorem write_ok (hM : World W K M) (hW : W.ok = true ∧ c.w = W) (n : Nat) (T : Ty) : Body.GoOk (bodySide W M c) K T (write n T) := by
  exact body_if_ok hW (ex_does hM) (more := Body.nothing) (fun n go _ => Body.nothing_ok (go := go) (n := n)) n
omit [JHost] in
theorem loops {cx} : Body.Loops (bodySide W M cx) fun σ b P => ∃ v, (∃ n, loop n M σ b = some v) ∧ P v where
  done := fun {σ} {b : B} {P} ⟨r, hr, v, hq, p⟩ => by
    obtain rfl := told.1 hq
    obtain ⟨m, hm⟩ := fuel hr
    cases b with | mk ss e =>
    exact ⟨v, ⟨m + 2, by simp only [loop, Model.block]; rw [show stmts m M σ ss e = _ from hm]; rfl⟩, p⟩
  again := fun {σ} {b : B} {P} ⟨r, hr, σ1, hq, h⟩ => by
    obtain ⟨v, ⟨m2, h2⟩, p⟩ := h _ .pop
    obtain ⟨m, hm⟩ := fuel hr
    cases b with | mk ss e =>
    refine ⟨v, ⟨max (m + 1) m2 + 1, ?_⟩, p⟩
    have h1 : Model.block (m + 1) M σ (.mk ss e) = some (r.leave σ) := by simp only [Model.block]; rw [show stmts m M σ ss e = _ from hm]; rfl
    simp only [loop]; rw [block_more (Nat.le_max_left _ _) _ h1]
    rcases hq.imp told.2.1 told.2.2 with rfl | rfl <;> exact loop_more (Nat.le_max_right _ _) _ h2

/-- A function's body, where its calls and those of its callbacks do what they should. -/
theorem fn_ok (hM : World W K M) (hB : Base W c) {n name f ts r g} (h : fn n c name f ts r = some g) (hn : f.params.Nodup) {ws vs w} (hv : SameL W ts ws vs) (hr : DRuns K f ws w) :
    g.params.length = vs.length ∧ ∃ v, (∃ n, runFn n M g.loop (g.params.zip vs).reverse g.body = some v) ∧ Same W r w v := by
  obtain ⟨⟨ps, b⟩, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, _, _, h4⟩ := Body.fn_ok loops (write_ok hM ⟨hB.ok, hB.w⟩ n r) (fun _ _ h => by cases h) (hB.toBody rfl) hb hn (Typed.sames hv) hr
  refine ⟨h1, ?_⟩
  unfold runFn
  split at h4 <;> rename_i hlp <;> simp only [hlp, ite_true, Bool.false_eq_true, ite_false]
  · exact h4
  · obtain ⟨res, hr, v, hq, sv⟩ := h4
    obtain ⟨m, hm⟩ := fuel hr
    cases b with | mk ss e =>
    refine ⟨v, ⟨m + 1, ?_⟩, sv⟩
    simp only [Model.block]; rw [show stmts m M _ ss e = _ from hm]
    rcases hq.imp told.1 (Exists.imp fun _ => told.2.2) with rfl | ⟨_, rfl⟩ <;> rfl

/-- Whether a read Rust function agrees with the proved tree's `fn`. -/
def agreesFn (tr gf : Code.Fn) : Bool :=
  decide (gf.params = tr.params) && gf.loop == tr.loop && agreesB tr.body gf.body

abbrev File (W : Tree.W) (Fs : List (Table String)) (P : JProg) (M : Module) : Prop :=
  Typed.File rustModSpec fn agreesFn W Fs P M

abbrev HostOk (W : Tree.W) (M : Module) : Prop := Typed.HostOk rustModSpec W M

theorem callStep : Typed.CallStep rustModSpec fn agreesFn := by
  intro W K M c n g fn' ts t tr gf ws vs w hM hB h1 hn h2 h3 hv hr
  simp only [agreesFn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
  obtain ⟨⟨h3a, h3b⟩, h3c⟩ := h3
  obtain ⟨hl, v, ⟨m, hm⟩, sv⟩ := fn_ok hM hB h1 hn hv hr
  have : ∃ m, runFn m M gf.loop (gf.params.zip vs).reverse gf.body = some v := by
    rw [h3b, h3a]; unfold runFn at hm ⊢
    split at hm
    · rename_i hlp; simp only [hlp, ite_true]
      obtain ⟨m', h⟩ := loop_agrees h3c m hm; exact ⟨m', h m' (Nat.le_refl _)⟩
    · rename_i hlp; simp only [hlp, Bool.false_eq_true, ite_false]
      split at hm <;> cases hm
      all_goals (rename_i hb; obtain ⟨m', h⟩ := block_agrees m _ _ h3c hb; exact ⟨m', by have h := h m' (Nat.le_refl _); dsimp only at h; rw [h]⟩)
  obtain ⟨m', h⟩ := this
  refine ⟨v, Gives.of (fun n => (step n).call M g vs) ⟨m' + 1, ?_⟩, sv⟩
  simp only [Model.call, h2]
  rw [ite_eq_right (by rw [h3a, hl]; simp)]
  unfold runFn at h; split at h <;> rename_i hlp
  · rw [ite_eq_left hlp]; exact h
  · rw [ite_eq_right hlp]; exact h

/-- **Every function of the file gives, for every arguments for which the proved program gives something, the same.** -/
theorem call_ok {P : JProg} {Fs} (hF : File W Fs P M) (hH : HostOk W M) (hW : W.fns ∈ Fs) {f g ts t d ws w vs} (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, t))
    (hv : SameL W ts ws vs) (h : Depth P d f ws w) : ∃ v, Gives (Model.call · M g vs) v ∧ Same W t w v :=
  Typed.call_ok callStep hF hH hW hg hsig hv h
end Leanto.Backend.Rust.Tree
