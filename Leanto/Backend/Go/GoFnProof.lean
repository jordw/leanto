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
open Check.Read Model
open Flow.Body (Left)
attribute [local instance] goLang

/-- What a function is written with, before its first name. -/
structure Base (W : Tree.W) (c : Cx) : Prop where
  w : c.w = W
  ok : W.ok = true
  free : ∀ l x, c.free l x ∉ l
  reserved : ∀ y ∈ W.reserved, y ∈ c.taken
  vars : c.vars = []
  unset : c.unset = []
  facts : c.facts = []
  nots : c.nots = []

variable [JHost] {W : W} {K : Calls} {M : Module} {c cx : Cx}

omit [JHost] in
theorem sames : ∀ {ts ws vs}, SameL W ts ws vs → Body.Sames (goSide W M cx) ts ws vs
  | [], _, _, h => by cases h; exact .nil
  | _ :: _, _, _, h => by cases h with | cons a b => exact .cons a (sames b)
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
  have hB' : Body.Base (goSide W M c) c := ⟨hB.w, fun l x => ⟨hB.free l x, fun k h => hB.free l x (k _ h)⟩, hB.reserved, hB.vars, ⟨hB.unset, hB.facts, hB.nots⟩⟩
  obtain ⟨hl, _, _, hg⟩ := Body.fn_ok loops hG (fun _ => rfl) hB' hb hn (sames hv) hr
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

/-- `W` where the functions have the names `fs`: each package has its own. -/
def W.names (W : Tree.W) (fs : Table String) : Tree.W := { W with fns := fs }
omit [JHost] in
/-- How a value is held isn't a matter of the functions' names. -/
theorem Same.at {W : Tree.W} (fs) {t w v} (h : Same W t w v) : Same (W.names fs) t w v := by
  refine Same.rec (motive_1 := fun t w v _ => Same (W.names fs) t w v) (motive_2 := fun ts ws vs _ => SameL (W.names fs) ts ws vs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intros; exact .nat
  · intros; exact .int
  · intros; exact .str
  · intro _ h; exact .chr h
  · intro _ _ h; exact .u h
  · intros; exact .bool
  · intros; exact .fn
  · intro _ _ _ _ h; exact .arr h
  · intro _ _ a b; exact .noChars a b
  · intro _ _ _ _ _ _ _ a b c d _ e; exact .chars a b c d e
  · intro _ _ a b; exact .nil a b
  · intro _ _ _ _ _ _ _ _ _ a b c _ _ d e; exact .cons a b c d e
  · intro _ _ a b; exact .none a b
  · intro _ _ _ _ _ _ _ _ a b c _ d; exact .some a b c d
  · intro _ _ a b; exact .leaf a b
  · intro _ _ _ _ _ _ _ a b c _ d; exact .node a b c d
  · intro _ _ _ _ _ _ a b c d _ e; exact .pair a b c d e
  · intro _ _ _ a b c d; exact .enum a b c d
  · intro _ _ _ _ _ _ a b c d _ e; exact .struct a b c d e
  · intro _ _ _ _ _ _ a b c d _ e; exact .union a b c d e
  · exact .nil
  · intro _ _ _ _ _ _ _ _ a b; exact .cons a b
omit [JHost] in
theorem SameL.at {W : Tree.W} (fs) : ∀ {ts ws vs}, SameL W ts ws vs → SameL (W.names fs) ts ws vs
  | [], _, _, h => by cases h; exact .nil
  | _ :: _, _, _, h => by cases h with | cons a b => exact .cons (a.at fs) (SameL.at fs b)

/-- What the check of the files says, where `Fs` has the names of the functions in each: a function of the proved program that a file
names is there, and agrees with the tree that `fn` writes in the file that has it. -/
structure File (W : Tree.W) (Fs : List (Table String)) (P : JProg) (M : Module) : Prop where
  builtin : ∀ b ∈ builtins, M.fns.find? (·.name == b) = none
  fns : ∀ fs ∈ Fs, ∀ f fn' g ts t, P.lookup f = some fn' → fs.lookup f = some g → W.sigs.lookup f = some (ts, t) → fn'.params.Nodup ∧
    ∃ fs' ∈ Fs, ∃ c, Base (W.names fs') c ∧ ∃ n tr gf, fn n c g fn' ts t = some tr ∧ M.fns.find? (·.name == g) = some gf ∧ gf.params.map (·.1) = tr.params.map (·.1) ∧ agreesS tr.body gf.body = true
/-- Callbacks give what the host's functions do. -/
def HostOk (W : Tree.W) (M : Module) : Prop :=
  ∀ k τ ws w vs, JHost.host k τ ws = some w → SameL W τ.uncurry.1 ws vs → ∃ v, M.host k vs = some v ∧ Same W τ.uncurry.2 w v
theorem HostOk.at {W : Tree.W} {M : Module} (h : HostOk W M) (fs) : HostOk (W.names fs) M := fun k τ ws w vs e s =>
  let ⟨v, a, b⟩ := h k τ ws w vs e (s.at W.fns); ⟨v, a, b.at fs⟩
/-- Every call that goes `d` deep in the proved program gives the same in the file. -/
theorem world_ok {P : JProg} {Fs} (hF : File W Fs P M) (hH : HostOk W M) : ∀ d, ∀ fs ∈ Fs, World (W.names fs) (Depth P d) M
  | 0, fs, _ => ⟨hF.builtin, fun _ _ _ _ _ _ _ h => h.elim, hH.at fs⟩
  | d + 1, fs, hfs => by
    refine ⟨hF.builtin, fun f ws w g ts t vs h hg hsig hv => ?_, hH.at fs⟩
    obtain ⟨fn', hP, hr⟩ := h
    obtain ⟨hn, fs', hfs', c, hB, n, tr, gf, h1, h2, h3, h4⟩ := hF.fns fs hfs f fn' g ts t hP hg hsig
    obtain ⟨hl, v, ⟨m, hm⟩, sv⟩ := fn_ok (world_ok hF hH d fs' hfs') hB h1 hn (hv.at fs') hr
    refine ⟨by rw [h2]; rfl, v, once_gives (n := m + 1) (fun n => (up n).cl _ _) ?_, sv.at fs⟩
    have hm := hm m (Nat.le_refl _); dsimp only at hm
    have hl' : gf.params.length = vs.length := by rw [← hl]; simpa using congrArg List.length h3
    rw [call, h2]; dsimp only
    rw [ite_eq_right (by simp [hl']), h3, ← (agree M m).stmts h4, hm]
/-- **Every function of the files gives, for every arguments for which the proved program gives something, the same.** -/
theorem call_ok {P : JProg} {Fs} (hF : File W Fs P M) (hH : HostOk W M) (hW : W.fns ∈ Fs) {f g ts t d ws w vs} (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, t))
    (hv : SameL W ts ws vs) (h : Depth P d f ws w) : ∃ v, Gives (Model.call · M g vs) v ∧ Same W t w v :=
  ((world_ok hF hH d _ hW).call f ws w g ts t vs h hg hsig hv).2

end Leanto.Backend.Go.Tree
