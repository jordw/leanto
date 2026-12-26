import Leanto.Backend.Rust.BodySwitch
/-!
# Functions do what the proved tree's do

A function's parameters, its loop, and the calls of a file's functions to each other: `call_ok`.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Read (RE St B Pat blockLike)
open Model
attribute [local instance] rustLang

section
variable {W : W} {c c' : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty}

/-- Nothing is known but the variables, which all have their values. -/
structure Plain (c : Cx) : Prop where
  unset : c.unset = []
  facts : c.facts = []
  nots : c.nots = []
theorem Plain.declare (h : Plain c) {x} : Plain (c.declare x t).1 := by
  obtain ⟨a, b, d⟩ := h; constructor <;> simp [Cx.declare, Cx.forget, a, b, d]
theorem Plain.past (h : Plain c) {s} : c.past s = c := by
  obtain ⟨a, b, d⟩ := h; cases c; simp_all [Cx.past]
/-- What a file is written with, before the first name of a function. -/
structure Base (W : Tree.W) (c : Cx) : Prop where
  w : c.w = W
  ok : W.ok = true
  free : ∀ l x, c.free l x ∉ l
  reserved : ∀ y ∈ W.reserved, y ∈ c.taken
  vars : c.vars = []
  plain : Plain c
theorem Base.state (h : Base W c) : State W c [] [] := by
  refine ⟨h.w, h.ok, h.free, fun y hy => ⟨h.reserved y hy, rfl⟩, ?_, ?_, .nil, nofun, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [h.vars, h.plain.facts, h.plain.nots]

/-- The parameters' names. -/
def params (c : Cx) : List (String × Ty) → Cx × List String
  | [] => (c, [])
  | (x, t) :: ps => let (c', y) := c.declare x t; let r := params c' ps; (r.1, y :: r.2)
theorem params_eq : ∀ {l : List (String × Ty)} {c : Cx} {ps}, l.foldl (init := (c, ps)) (fun (p : Cx × List String) (q : String × Ty) => ((p.1.declare q.1 q.2).1, p.2 ++ [(p.1.declare q.1 q.2).2])) =
    ((params c l).1, ps ++ (params c l).2)
  | [], _, _ => by simp [params]
  | (x, t) :: l, c, ps => by rw [List.foldl_cons, params_eq]; simp [params]
theorem params_ok : ∀ {xs : List String} {ts js vs c ρ σ}, State W c ρ σ → Plain c → (∀ x ∈ xs, x ∉ ρ.map (·.1) ∧ c.vars.lookup x = none) → xs.Nodup → SameL W ts js vs → xs.length = js.length →
    State W (params c (xs.zip ts)).1 (ρ ++ xs.zip js) (((params c (xs.zip ts)).2.zip vs).reverse ++ σ) ∧ Plain (params c (xs.zip ts)).1 ∧ (params c (xs.zip ts)).2.length = vs.length
  | [], _, _, _, _, _, _, hs, hp, _, _, h, hl => by
    cases h with
    | nil => simpa [params] using ⟨hs, hp⟩
    | cons => simp at hl
  | x :: xs, _, _, _, c, ρ, σ, hs, hp, hx, hn, h, hl => by
    cases h with
    | nil => simp at hl
    | @cons t ts j js v vs h1 h2 =>
    obtain ⟨hx0, hv⟩ := hx x (.head _)
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    have hl' : ∀ z, z ≠ x → (ρ ++ [(x, j)]).lookup z = ρ.lookup z := fun z hz => by
      rw [lookup_append, look_cons_ne hz]; simp
    have hd := state_declare (t := t) (v := v) (ρ' := ρ ++ [(x, j)]) (U := (c.declare x t).1.unset) hs hv hl'
      (by rw [List.map_append]; exact List.nodup_append.2 ⟨hs.once, by simp, by rintro a ha b hb rfl; simp at hb; exact hx0 (hb ▸ ha)⟩)
      (fun z hz h => by simp [hp.unset] at h)
      (fun _ w hw => by rw [lookup_append, look_none hx0, look_cons_eq] at hw; cases hw; exact h1) (fun z hz h => by simp [hp.declare.unset] at h)
    have hx' : ∀ z ∈ xs, z ∉ (ρ ++ [(x, j)]).map (·.1) ∧ (c.declare x t).1.vars.lookup z = none := fun z hz => by
      have ne : z ≠ x := fun e => n1 (e ▸ hz)
      obtain ⟨b1, b2⟩ := hx z (.tail _ hz)
      refine ⟨by simp only [List.map_append, List.mem_append, not_or]; exact ⟨b1, by simp [ne]⟩, ?_⟩
      exact (look_cons_ne ne).trans b2
    obtain ⟨a1, a2, a3⟩ := params_ok hd hp.declare hx' n2 h2 (by simpa using hl)
    rw [List.append_assoc] at a1
    refine ⟨?_, a2, by simp only [List.zip_cons_cons, params, List.length_cons, a3]⟩
    simp only [List.zip_cons_cons, params, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact a1
end

/-- The body of a function that gives a `T`, or some statements of it. -/
def write (n : Nat) (T : Ty) : Body.GoOf (List (String × String)) code := Body.sts T ex (Body.branches splits ex Body.nothing) n
/-- A function of type `ts → r`. -/
def fn (fuel : Nat) (c : Cx) (name : String) (f : JFn) (ts : List Ty) (r : Ty) : Option Read.Fn := do
  let (c, ps) := (f.params.zip ts).foldl (init := (c, ([] : List String))) fun (c, ps) (x, t) => let (c, y) := c.declare x t; (c, ps ++ [y])
  some ⟨name, ps, f.loop, ← write fuel r c (if f.loop then .round else .result) f.body Body.done⟩

variable [JHost] {W : W} {K : Calls} {M : Module} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {w : J}

/-- What a function's body gives, as `call` runs it. -/
def runFn (n : Nat) (M : Module) (lp : Bool) (σ : Model.Env) (b : B) : Option Val :=
  if lp then loop n M σ b else match Model.block n M σ b with | some (.val v _) | some (.ret v) => some v | _ => none
omit [JHost] in
theorem ghost_state (hs : Body.State (bodySide W M c) c ρ σ) : Body.Ghost (bodySide W M c) c ρ σ [] := ⟨hs, nofun⟩

omit [JHost] in
theorem told {r : Ctl} : (∀ {v}, asTold r = .ret v → r = .ret v) ∧ (∀ {σ}, asTold r = .cont σ → r = .cont σ) ∧ ∀ {v σ}, asTold r = .val v σ → r = .val v σ := by
  cases r <;> simp [asTold]
/-- **What `write` writes for statements does what they do.** -/
theorem write_ok (hM : World W K M) (hW : W.ok = true ∧ c.w = W) (n : Nat) (T : Ty) : Body.GoOk (bodySide W M c) K T (write n T) := by
  exact body_if_ok hW (ex_does hM) (more := Body.nothing) (fun n go _ => Body.nothing_ok (go := go) (n := n)) n
/-- A loop. -/
theorem loop_ok {F : Ty} (hM : World W K M) (hp : Plain c) (hW : W.ok = true ∧ c.w = W) {n b body} (h : write n F c .round body Body.done = some b) {ρ w} (hl : DLoop K ρ body w) :
    ∀ {σ}, Body.State (bodySide W M c) c ρ σ → ∃ v, (∃ n, loop n M σ b = some v) ∧ Same W F w v := by
  have hG := write_ok hM hW n F
  induction hl with
  | @done _ body _ hd =>
    intro σ hs
    obtain ⟨r, hr, v, hq, sv⟩ := hG.does (S := sets body) (Q := fun r => ∃ v, r = asTold (.ret v) ∧ Same W F _ v) (.start (ghost_state hs)) (fun _ => rfl) (fun _ h => h) Body.done_normal h
      (fun _ h => by cases h) hd (fun v hv => ⟨⟨v, rfl, hv⟩, nofun⟩)
    obtain rfl := told.1 hq
    obtain ⟨m, hm⟩ := fuel hr
    cases b with | mk ss e =>
    exact ⟨v, ⟨m + 2, by simp only [loop, Model.block]; rw [show stmts m M σ ss e = _ from hm]; rfl⟩, sv⟩
  | @again ρ' body ρ1 w hd _ ih =>
    intro σ hs
    obtain ⟨r, hr, σ1, hq, hS⟩ := hG.does (S := sets body) (Q := fun r => ∃ σ1, (r = .cont σ1 ∨ r = .val .unit σ1) ∧ Body.Since (bodySide W M c) (sets body) c ρ' σ ρ1 σ1) (.start (ghost_state hs)) (fun _ => rfl) (fun _ h => h)
      Body.done_normal h (fun _ h => by cases h) hd (fun σ1 h => ⟨⟨σ1, .inl rfl, h⟩, fun _ => ⟨σ1, .inr rfl, h⟩⟩)
    have hP := Body.ghost_past (s := .block body) (ghost_state hs) hS (fun x hx => by simpa only [sets1] using hx)
      (fun x y t w a _ d => hS.vals x y t w a (by rw [hp.unset]; rfl) d) (.inr rfl)
    rw [hp.past] at hP
    obtain ⟨v, ⟨m2, h2⟩, sv⟩ := ih h hP.state
    obtain ⟨m, hm⟩ := fuel hr
    cases b with | mk ss e =>
    refine ⟨v, ⟨max (m + 1) m2 + 1, ?_⟩, sv⟩
    have h1 : Model.block (m + 1) M σ (.mk ss e) = some (r.leave σ) := by simp only [Model.block]; rw [show stmts m M σ ss e = _ from hm]; rfl
    simp only [loop]; rw [block_more (Nat.le_max_left _ _) _ h1]
    rcases hq.imp told.2.1 told.2.2 with rfl | rfl <;> exact loop_more (Nat.le_max_right _ _) _ h2

/-- A function's body, where its calls and those of its callbacks do what they should. -/
theorem fn_ok (hM : World W K M) (hB : Base W c) {n name f ts r g} (h : fn n c name f ts r = some g) (hn : f.params.Nodup) {ws vs w} (hv : SameL W ts ws vs) (hr : DRuns K f ws w) :
    g.params.length = vs.length ∧ ∃ v, (∃ n, runFn n M g.loop (g.params.zip vs).reverse g.body = some v) ∧ Same W r w v := by
  obtain ⟨hl, hr⟩ := hr
  unfold fn at h
  simp only [Option.bind_eq_bind] at h
  rw [params_eq] at h
  simp only [List.nil_append, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨b, h, rfl⟩ := h
  obtain ⟨hs, hp, hlen⟩ := params_ok hB.state hB.plain (fun x _ => ⟨nofun, by rw [hB.vars]; rfl⟩) hn hv hl
  simp only [List.nil_append, List.append_nil] at hs
  have hW : W.ok = true ∧ _ = W := ⟨hB.ok, hs.w⟩
  have hs := state_out (M := M) hW hs
  refine ⟨hlen, ?_⟩
  unfold runFn
  split at hr
  · rename_i hlp; simp only [hlp, ite_true] at h ⊢
    exact loop_ok hM hp hW h hr hs
  · rename_i hlp; simp only [hlp, Bool.false_eq_true, ite_false] at h ⊢
    obtain ⟨res, hr, v, hq, sv⟩ := (write_ok hM hW n r).does (S := sets f.body) (Q := fun res => ∃ v, (res = .ret v ∨ ∃ σ1, res = .val v σ1) ∧ Same W r w v) (.start (ghost_state hs)) (fun _ => rfl)
      (fun _ h => h) Body.done_normal h (fun _ h => by cases h) hr (fun v hv => ⟨⟨v, .inl rfl, hv⟩, fun _ σ1 => ⟨v, .inr ⟨σ1, rfl⟩, hv⟩⟩)
    obtain ⟨m, hm⟩ := fuel hr
    cases b with | mk ss e =>
    refine ⟨v, ⟨m + 1, ?_⟩, sv⟩
    simp only [Model.block]; rw [show stmts m M _ ss e = _ from hm]
    rcases hq.imp told.1 (Exists.imp fun _ => told.2.2) with rfl | ⟨_, rfl⟩ <;> rfl

/-- `W` where the functions have the names `fs`: each file of a crate has its own. -/
def W.names (W : Tree.W) (fs : Table String) : Tree.W := { W with fns := fs }
omit [JHost] in
/-- How a value is held isn't a matter of the functions' names. -/
theorem Same.at {W : Tree.W} (fs) {t w v} (h : Same W t w v) : Same (W.names fs) t w v := by
  refine Same.rec (motive_1 := fun t w v _ => Same (W.names fs) t w v) (motive_2 := fun ts ws vs _ => SameL (W.names fs) ts ws vs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intros; exact .nat
  · intros; exact .int
  · intros; exact .str
  · intro _ h; exact .chr h
  · intro _ _ h; exact .u h
  · intros; exact .bool
  · intros; exact .fn
  · intro _ _ _ _ h; exact .arr h
  · intro _ _ a b; exact .nil a b
  · intro _ _ _ _ _ _ _ _ _ a b c _ _ d e; exact .cons a b c d e
  · intro _ _ a b; exact .none a b
  · intro _ _ _ _ _ _ _ _ a b c _ d; exact .some a b c d
  · intro _ _ a b; exact .leaf a b
  · intro _ _ _ _ _ _ _ a b c d _ e; exact .node a b c d e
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

/-- What the check of a crate's files says, where `Fs` has the names of the functions in each: a function of the proved program that
a file names is there, and agrees with the tree that `fn` writes in the file that has it. -/
structure File (W : Tree.W) (Fs : List (Table String)) (P : JProg) (M : Module) : Prop where
  noSome : M.fns.find? (·.name == "Some") = none
  fns : ∀ fs ∈ Fs, ∀ f fn' g ts t, P.lookup f = some fn' → fs.lookup f = some g → W.sigs.lookup f = some (ts, t) → fn'.params.Nodup ∧
    ∃ fs' ∈ Fs, ∃ c, Base (W.names fs') c ∧ ∃ n tr gf, fn n c g fn' ts t = some tr ∧ M.fns.find? (·.name == g) = some gf ∧ gf.params = tr.params ∧ gf.loop = tr.loop ∧ agreesB tr.body gf.body = true
/-- Callbacks give what the host's functions do. -/
def HostOk (W : Tree.W) (M : Module) : Prop :=
  ∀ k τ ws w vs, JHost.host k τ ws = some w → SameL W τ.uncurry.1 ws vs → ∃ v, M.host k vs = some v ∧ Same W τ.uncurry.2 w v
theorem HostOk.at {W : Tree.W} {M : Module} (h : HostOk W M) (fs) : HostOk (W.names fs) M := fun k τ ws w vs e s =>
  let ⟨v, a, b⟩ := h k τ ws w vs e (s.at W.fns); ⟨v, a, b.at fs⟩
/-- Every call that goes `d` deep in the proved program gives the same in the file. -/
theorem world_ok {P : JProg} {Fs} (hF : File W Fs P M) (hH : HostOk W M) : ∀ d, ∀ fs ∈ Fs, World (W.names fs) (Depth P d) M
  | 0, fs, _ => ⟨hF.noSome, fun _ _ _ _ _ _ _ h => h.elim, hH.at fs⟩
  | d + 1, fs, hfs => by
    refine ⟨hF.noSome, fun f ws w g ts t vs h hg hsig hv => ?_, hH.at fs⟩
    obtain ⟨fn', hP, hr⟩ := h
    obtain ⟨hn, fs', hfs', c, hB, n, tr, gf, h1, h2, h3, h4, h5⟩ := hF.fns fs hfs f fn' g ts t hP hg hsig
    obtain ⟨hl, v, ⟨m, hm⟩, sv⟩ := fn_ok (world_ok hF hH d fs' hfs') hB h1 hn (hv.at fs') hr
    refine ⟨by rw [h2]; rfl, v, ?_, sv.at fs⟩
    have : ∃ m, runFn m M gf.loop (gf.params.zip vs).reverse gf.body = some v := by
      rw [h4, h3]; unfold runFn at hm ⊢
      split at hm
      · rename_i hlp; simp only [hlp, ite_true]
        obtain ⟨m', h⟩ := loop_agrees h5 m hm; exact ⟨m', h m' (Nat.le_refl _)⟩
      · rename_i hlp; simp only [hlp, Bool.false_eq_true, ite_false]
        split at hm <;> cases hm
        all_goals (rename_i hb; obtain ⟨m', h⟩ := block_agrees m _ _ h5 hb; exact ⟨m', by have h := h m' (Nat.le_refl _); dsimp only at h; rw [h]⟩)
    obtain ⟨m', h⟩ := this
    refine Gives.of (fun n => (step n).call M g vs) ⟨m' + 1, ?_⟩
    simp only [Model.call, h2]
    rw [ite_eq_right (by rw [h3, hl]; simp)]
    unfold runFn at h; split at h <;> rename_i hlp
    · rw [ite_eq_left hlp]; exact h
    · rw [ite_eq_right hlp]; exact h
/-- **Every function of the file gives, for every arguments for which the proved program gives something, the same.** -/
theorem call_ok {P : JProg} {Fs} (hF : File W Fs P M) (hH : HostOk W M) (hW : W.fns ∈ Fs) {f g ts t d ws w vs} (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, t))
    (hv : SameL W ts ws vs) (h : Depth P d f ws w) : ∃ v, Gives (Model.call · M g vs) v ∧ Same W t w v :=
  ((world_ok hF hH d _ hW).call f ws w g ts t vs h hg hsig hv).2
end Leanto.Backend.Rust.Tree
