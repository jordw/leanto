import Leanto.Backend.Go.GoStmtProof
import Leanto.Backend.Go.GoAgree
/-!
# Functions, and all of a file's

`fn_ok`: what `fn` writes gives what the function of the proved tree gives. `call_ok`: so do the functions of files that agree with it.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Check.Read Model
attribute [local instance] goLang

/-- What a function is written with: `c` has the names and the types of all its variables. -/
structure Base (W : Tree.W) (c : Cx) : Prop where
  w : c.w = W
  ok : W.ok = true
  free : ∀ l x, c.free l x ∉ l
  reserved : ∀ y ∈ W.reserved, y ∈ c.taken
  apart : (c.vars.map (·.2.1)).Nodup
  names : ∀ y ∈ c.vars.map (·.2.1), y ∈ c.taken ∧ y ∉ W.reserved
  unset : c.unset = []
  facts : c.facts = []
  nots : c.nots = []

/-! ## Parameters -/

section
variable {W : W} {N : Names} {c : Cx}
theorem Base.same (h : Base W c) {x x' y t t'} (h1 : c.vars.lookup x = some (y, t)) (h2 : c.vars.lookup x' = some (y, t')) : x = x' := by
  have := pick (f := fun p : String × String × Ty => p.2.1) (a := (x, y, t)) (b := (x', y, t')) rfl h.apart (lookup_mem h1) (lookup_mem h2)
  exact congrArg (·.1) this
/-- The names that the parameters have. -/
theorem names_ok : ∀ {xs ps : List String}, xs.mapM (fun x => (N.lookup x).map (·.1)) = some ps → ps.length = xs.length ∧ ∀ y ∈ ps, ∃ x ∈ xs, ∃ t, N.lookup x = some (y, t)
  | [], ps, h => by cases h; exact ⟨rfl, nofun⟩
  | x :: xs, ps, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨a, b⟩ := names_ok h2
    obtain ⟨⟨y', t⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
    refine ⟨by simp [a], fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨x, .head _, t, h3⟩
    · obtain ⟨x', hx, t', e⟩ := b z hz; exact ⟨x', .tail _ hx, t', e⟩
theorem names_apart (hb : Base W c) : ∀ {xs ps : List String}, xs.Nodup → xs.mapM (fun x => (c.vars.lookup x).map (·.1)) = some ps → ps.Nodup
  | [], ps, _, h => by cases h; exact .nil
  | x :: xs, ps, hn, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨⟨y', t⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    refine List.nodup_cons.2 ⟨fun hy => ?_, names_apart hb n2 h2⟩
    obtain ⟨x', hx, t', e⟩ := (names_ok h2).2 _ hy
    exact n1 (hb.same h3 e ▸ hx)
/-- Each parameter's name, type and values. -/
theorem params_at : ∀ {xs ps : List String} {ts : List Ty} {ws vs}, xs.mapM (fun x => (N.lookup x).map (·.1)) = some ps → SameL W ts ws vs →
    ∀ x y t, (xs.zip (ps.zip ts)).lookup x = some (y, t) → (∃ t', N.lookup x = some (y, t')) ∧ y ∈ ps ∧ ∀ w, (xs.zip ws).lookup x = some w → ∃ v, (y, v) ∈ ps.zip vs ∧ Same W t w v
  | [], _, _, _, _, _, _ => nofun
  | a :: xs, ps, _, _, _, h, hv => by
    rw [List.mapM_cons] at h
    obtain ⟨b, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ps, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨⟨b, t0⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
    cases hv with
    | nil => intro x y t h; simp at h
    | cons hv hvs =>
      intro x y t h
      simp only [List.zip_cons_cons] at h ⊢
      by_cases e : x = a
      · subst e; rw [look_cons_eq] at h; cases h
        exact ⟨⟨_, h3⟩, .head _, fun w hw => by rw [look_cons_eq] at hw; cases hw; exact ⟨_, .head _, hv⟩⟩
      · rw [look_cons_ne e] at h
        obtain ⟨a1, a2, a3⟩ := params_at h2 hvs x y t h
        refine ⟨a1, .tail _ a2, fun w hw => ?_⟩
        rw [look_cons_ne e] at hw
        obtain ⟨v, b1, b2⟩ := a3 w hw; exact ⟨v, .tail _ b1, b2⟩
theorem zip_names {α β} : ∀ {a : List α} {b : List β}, a.length = b.length → (a.zip b).map (·.1) = a
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by simp only [List.zip_cons_cons, List.map_cons, zip_names (a := as) (b := bs) (by simpa using h)]
theorem sameL_len {ts ws vs} (h : SameL W ts ws vs) : ts.length = ws.length ∧ vs.length = ws.length := by
  induction ts generalizing ws vs with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons t ts ih => cases h with | cons a b => obtain ⟨x, y⟩ := ih b; exact ⟨by simp [x], by simp [y]⟩
theorem params_ok (hb : Base W c) {xs ps : List String} {ts ws vs} (hn : xs.Nodup) (h : xs.mapM (fun x => (c.vars.lookup x).map (·.1)) = some ps) (hv : SameL W ts ws vs) (hl : xs.length = ws.length) :
    At W c.vars { c with vars := xs.zip (ps.zip ts) } (xs.zip ws) (ps.zip vs).reverse := by
  obtain ⟨l1, l2⟩ := sameL_len hv
  obtain ⟨hp, hpn⟩ := names_ok h
  have hpp := names_apart hb hn h
  have e1 : (xs.zip ws).map (·.1) = xs := zip_names hl
  have e2 : (ps.zip vs).reverse.map (·.1) = ps.reverse := by rw [List.map_reverse, zip_names (by omega)]
  have e3 : (xs.zip (ps.zip ts)).map (·.1) = xs := zip_names (by simp; omega)
  have at' := params_at (N := c.vars) h hv
  have known : ∀ y ∈ ps, y ∈ c.taken ∧ y ∉ W.reserved := fun y hy => by
    obtain ⟨x, _, t, e⟩ := hpn y hy; exact hb.names y (List.mem_map_of_mem (f := fun p : String × String × Ty => p.2.1) (lookup_mem e))
  refine ⟨⟨hb.w, hb.ok, hb.free, hb.reserved, ?_, ?_, by rw [e1]; exact hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, fun _ _ _ _ _ => hb.same, ?_, ?_⟩, ?_⟩
  · intro y hy; rw [e2] at hy; exact (known y (by simpa using hy)).2
  · intro x y t h; exact known y (at' x y t h).2.1
  · intro x hx; rw [e1] at hx
    unfold Cx.has; rw [Bool.or_eq_true]; exact .inl (in_vnames.1 (by rw [e3]; exact hx))
  · intro x x' y t t' h h'
    obtain ⟨⟨_, a⟩, _⟩ := at' x y t h; obtain ⟨⟨_, b⟩, _⟩ := at' x' y t' h'; exact hb.same a b
  · intro x y t w h _ hw
    obtain ⟨v, a, b⟩ := (at' x y t h).2.2 w hw
    exact ⟨v, lookup_of_mem (by rw [e2]; exact (List.reverse_perm ps).nodup_iff.2 hpp) (List.mem_reverse.2 a), b⟩
  all_goals (try (intro p t k y hm; exact absurd hm (by rw [show ({ c with vars := xs.zip (ps.zip ts) } : Cx).facts = [] from hb.facts]; nofun)))
  · intro p t k hm; exact absurd hm (by rw [show ({ c with vars := xs.zip (ps.zip ts) } : Cx).nots = [] from hb.nots]; nofun)
  · intro x y t h; exact (at' x y t h).1
  · intro x y t h; exact hb.names y (List.mem_map_of_mem (f := fun p : String × String × Ty => p.2.1) (lookup_mem h))
  · intro x y t h; exact in_vnames.1 (by rw [e2]; simpa using (at' x y t h).2.1)
end

/-! ## Bodies -/

variable [JHost] {W : W} {N : Names} {K : Calls} {M : Module} {c : Cx} {ρ : JEnv} {σ σ1 : Model.Env} {T t : Ty} {w : J} {v : Val} {b : Code}

omit [JHost] in
theorem loop_done (h : Gives (stmts · M σ b) (.ret v)) : Gives (loop · M σ b) v := by
  obtain ⟨n, h⟩ := h; have h := h n (Nat.le_refl _); dsimp only at h
  exact once_gives (n := n + 1) (fun n => (up n).lp _ _) (by rw [loop, h]; rfl)
omit [JHost] in
theorem loop_again {r} (h : Gives (stmts · M σ b) r) (hr : r = .next σ1 ∨ r = .cont σ1) (h' : Gives (loop · M (Model.pop σ σ1) b) v) : Gives (loop · M σ b) v := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  have h := h (max n m) (by omega); have h' := h' (max n m) (by omega); dsimp only at h h'
  refine once_gives (n := max n m + 1) (fun n => (up n).lp _ _) ?_
  rw [loop, h]; rcases hr with rfl | rfl <;> exact h'
/-- A function that goes round. -/
theorem loop_ok (hM : World W K M) {n body} (h : sts n N T c true body = some b) (h1 : c.unset = []) (h2 : c.facts = []) (h3 : c.nots = []) {ρ w} (hl : DLoop K ρ body w) :
    ∀ {σ}, At W N c ρ σ → ∃ v, Gives (loop · M σ b) v ∧ Same W T w v := by
  induction hl with
  | done hd =>
    intro σ hs
    obtain ⟨r, a, hr⟩ := sts_ok hM n _ _ _ _ _ h σ _ hs hd
    cases hr with | ret hv => exact ⟨_, loop_done a, hv⟩
  | @again ρ body ρ1 w hd _ ih =>
    intro σ hs
    obtain ⟨r, a, hr⟩ := sts_ok hM n _ _ _ _ _ h σ _ hs hd
    have next : ∀ σ1, (r = .next σ1 ∨ r = .cont σ1) → After W c (sets body) (fun _ => false) ρ σ ρ1 σ1 → ∃ v, Gives (loop · M σ b) v ∧ Same W T w v := by
      intro σ1 e hA
      have hA := hA.popJ.popG
      obtain ⟨v, h4, h5⟩ := ih h (hA.at hs (by obtain ⟨E, e⟩ := hA.ext; exact (jpop (by
          cases hr with | cont hA => exact hA.ext | last _ hA => exact hA.ext) (by cases hr with | cont hA => exact hA.once | last _ hA => exact hA.once)).1)
        ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => .inl h, fun f h => absurd h (by rw [h2]; nofun), fun f h => absurd h (by rw [h3]; nofun)⟩)
      exact ⟨v, loop_again a e h4, h5⟩
    cases hr with
    | cont hA => exact next _ (.inr rfl) hA
    | last _ hA => exact next _ (.inl rfl) hA

/-- A function, where its calls and those of its callbacks do what they should. -/
theorem fn_ok (hM : World W K M) (hB : Base W c) {n name f ts r g} (h : fn n c name f ts r = some g) (hn : f.params.Nodup) {ws vs w} (hv : SameL W ts ws vs) (hr : DRuns K f ws w) :
    g.params.length = vs.length ∧ ∃ v, Gives (stmts · M ((g.params.map (·.1)).zip vs).reverse g.body) (.ret v) ∧ Same W r w v := by
  obtain ⟨hl, hr⟩ := hr
  unfold fn at h
  obtain ⟨ps, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have hs := params_ok hB hn h1 hv hl
  have e : (ps.map fun y => (y, "")).map (·.1) = ps := by simp [Function.comp_def]
  refine ⟨by simp [(names_ok h1).1, hl, (sameL_len hv).2], ?_⟩
  dsimp only; rw [e]
  split at hr
  · rename_i hlp; simp only [hlp, ite_true] at h2 ⊢
    obtain ⟨v, a, hv⟩ := loop_ok hM h2 hB.unset hB.facts hB.nots hr hs
    exact ⟨v, gives_one ((Gives.map (k := Ctl.ret) a).succ fun _ => by rw [stmt]), hv⟩
  · rename_i hlp; simp only [hlp, Bool.false_eq_true, ite_false] at h2 ⊢
    obtain ⟨r, a, hr⟩ := sts_ok hM n _ _ _ _ _ h2 _ _ hs hr
    cases hr with | ret hv => exact ⟨_, a, hv⟩

/-! ## Files -/

/-- `W` where the functions have the names `fs`: each package has its own. -/
def W.names (W : Tree.W) (fs : List (String × String)) : Tree.W := { W with fns := fs }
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
structure File (W : Tree.W) (Fs : List (List (String × String))) (P : JProg) (M : Module) : Prop where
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
