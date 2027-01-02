import Leanto.Backend.Go.GoIf
import Leanto.Backend.Flow.BodyFn
import Leanto.Backend.Go.GoAgree
/-!
# Functions, and all of a file's

`fn_ok`: what `fn` writes gives what the function of the proved tree gives. `call_ok`: so do the functions of files that agree with it.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Check.Code Model
open Flow.Body (Left)
attribute [local instance] goLang

/-- What a function is written with, before its first name. -/
abbrev Base (W : Tree.W) (c : Cx) : Prop := Typed.Base goStateSpec W c

variable [JHost] {W : W} {K : Calls} {M : Module} {c cx : Cx}

omit [JHost] in
theorem loops : Body.Loops (goSide W M cx) fun σ b P => ∃ v, Gives (loop · M σ b) v ∧ P v where
  done := fun {σ} {b : List S} {P} h => by
    obtain ⟨r, _, ⟨n, g⟩, l, v, rfl, p⟩ := h
    cases l
    exact ⟨v, once_gives (f := (loop · M σ b)) (n := n + 1) (fun n => (up n).lp _ _) (by have g := g n (Nat.le_refl _); dsimp only at g; rw [loop, g]; rfl), p⟩
  again := fun {σ} {b : List S} {P} h => by
    obtain ⟨r, r', ⟨n, g⟩, l, σ2, hr, q⟩ := h
    have : ∃ σ1, (r = .next σ1 ∨ r = .cont σ1) ∧ Left σ σ2 (Model.pop σ σ1) := by
      rcases hr with rfl | rfl
      · cases l with | cont a b => exact ⟨_, .inr rfl, left_pop b⟩
      · cases l with | next a b => exact ⟨_, .inl rfl, left_pop b⟩
    obtain ⟨σ1, hr, h1⟩ := this
    obtain ⟨v, ⟨m, g'⟩, p⟩ := q _ h1
    refine ⟨v, ?_, p⟩
    have g := g (max n m) (by omega); have g' := g' (max n m) (by omega); dsimp only at g g'
    refine once_gives (f := (loop · M σ b)) (n := max n m + 1) (fun n => (up n).lp _ _) ?_
    rw [loop, g]; rcases hr with rfl | rfl <;> exact g'
/-- A function, where its calls and those of its callbacks do what they should. -/
theorem fn_ok (hM : World W K M) (hB : Base W c) {n name f ts r g} (h : fn n c name f ts r = some g) (hn : f.params.Nodup) {ws vs w} (hv : SameL W ts ws vs) (hr : DRuns K f ws w) :
    g.params.length = vs.length ∧ ∃ v, Gives (stmts · M ((g.params.map (·.1)).zip vs).reverse g.body) (.ret v) ∧ Same W r w v := by
  have hG := write_ok (cx := c) ⟨hB.ok, hB.w⟩ (fun n => ⟨ex_does hM n, ex_quiet n⟩) r n
  obtain ⟨⟨ps, b⟩, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hl, _, _, hg⟩ := Body.fn_ok loops hG (fun _ => rfl) (hB.toBody rfl) hb hn (Typed.sames hv) hr
  have names : (ps.map (·, "")).map (·.1) = ps := by simp [Function.comp_def]
  refine ⟨by simpa using hl, ?_⟩
  dsimp only; rw [names]
  split at hg <;> rename_i hlp <;> simp only [hlp, ite_true, Bool.false_eq_true, ite_false]
  · obtain ⟨v, a, s⟩ := hg
    exact ⟨v, gives_one ((Gives.map (k := Ctl.ret) a).succ fun _ => by rw [stmt]), s⟩
  · obtain ⟨r1, r', g, l, v, hr, s⟩ := hg
    rcases hr with rfl | ⟨σ1, rfl⟩
    · cases l; exact ⟨v, g, s⟩
    · cases l; have := Same.held s; cases this

/-! ## Files -/

/-- Whether a read Go function agrees with the proved tree's `fn`. -/
def agreesFn (tr gf : Fun) : Bool :=
  decide (gf.params.map (·.1) = tr.params.map (·.1)) && agreesS tr.body gf.body

abbrev File (W : Tree.W) (Fs : List (Table String)) (P : JProg) (M : Module) : Prop :=
  Typed.File goModSpec fn agreesFn W Fs P M

abbrev HostOk (W : Tree.W) (M : Module) : Prop := Typed.HostOk goModSpec W M

theorem callStep : Typed.CallStep goModSpec fn agreesFn := by
  intro W K M c n g fn' ts t tr gf ws vs w hM hB h1 hn h2 h3 hv hr
  simp only [agreesFn, Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨hl, v, ⟨m, hm⟩, sv⟩ := fn_ok hM hB h1 hn hv hr
  refine ⟨v, once_gives (n := m + 1) (fun n => (up n).cl _ _) ?_, sv⟩
  have hm := hm m (Nat.le_refl _); dsimp only at hm
  have hl' : gf.params.length = vs.length := by rw [← hl]; simpa using congrArg List.length h3.1
  rw [call, h2]; dsimp only
  rw [ite_eq_right (by simp [hl']), h3.1, ← (agree M m).stmts h3.2, hm]

/-- **Every function of the files gives, for every arguments for which the proved program gives something, the same.** -/
theorem call_ok {P : JProg} {Fs} (hF : File W Fs P M) (hH : HostOk W M) (hW : W.fns ∈ Fs) {f g ts t d ws w vs} (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, t))
    (hv : SameL W ts ws vs) (h : Depth P d f ws w) : ∃ v, Gives (Model.call · M g vs) v ∧ Same W t w v :=
  Typed.call_ok callStep hF hH hW hg hsig hv h

end Leanto.Backend.Go.Tree
