import Leanto.Backend.Dyn.HowProof
/-!
# Functions, and all of a file's

`fn_ok`: what `fn` writes gives what the function of the proved tree gives. `call_ok`: so do the functions of files that agree with it.
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn

/-! ## What types are written is of no matter -/

section
variable [Dy] {M : Module}
theorem caseOf_bare {v} : ∀ {cs : List (List X × Option String × List S)} {d}, caseOf M v (bareC cs) (d.map bareS) = (caseOf M v cs d).map fun p => (p.1, bareS p.2)
  | [], d => by cases d <;> rfl
  | (ls, y, b) :: cs, d => by simp only [bareC, caseOf]; split; rfl; exact caseOf_bare
theorem bare_all : ∀ n, (∀ σ s, stmt n M σ (bare1 s) = stmt n M σ s) ∧ (∀ σ ss, stmts n M σ (bareS ss) = stmts n M σ ss) ∧ ∀ σ b, loop n M σ (bareS b) = loop n M σ b
  | 0 => ⟨fun _ _ => by rw [stmt, stmt], fun _ _ => by rw [stmts, stmts], fun _ _ => by rw [loop, loop]⟩
  | n + 1 => by
    obtain ⟨i1, i2, i3⟩ := bare_all n
    refine ⟨fun σ s => ?_, fun σ ss => ?_, fun σ b => ?_⟩
    · cases s with
      | decl x _ e => cases e <;> simp only [bare1, stmt]
      | set => rfl
      | block b => simp only [bare1, stmt, i2]
      | loop b => simp only [bare1, stmt, i3]
      | ifS q a b =>
        simp only [bare1]
        by_cases h : ∃ e ts y, q = .isA e ts (some y)
        · obtain ⟨e, ts, y, rfl⟩ := h; simp only [stmt, i2]
        · rw [stmt, stmt]
          · simp only [i2]
          · exact fun e ts y h' => h ⟨e, ts, y, h'⟩
          · exact fun e ts y h' => h ⟨e, ts, y, h'⟩
      | switch e cs d =>
        have key : ∀ v (d : Option (List S)), ((caseOf M v (bareC cs) (d.map bareS)).bind fun (y, b) => stmts n M (named y v σ) b) = (caseOf M v cs d).bind fun (y, b) => stmts n M (named y v σ) b := by
          intro v d; rw [caseOf_bare]; cases caseOf M v cs d <;> simp [i2]
        cases d with
        | none => simp only [bare1, stmt]; congr 1; funext v; exact key v none
        | some d => simp only [bare1, stmt]; congr 1; funext v; exact key v (some d)
      | _ => rfl
    · cases ss with
      | nil => rfl
      | cons s ss => simp only [bareS, stmts, i1, i2]
    · simp only [loop, i2, i3]
theorem bare_same {n σ ss} : stmts n M σ (bareS ss) = stmts n M σ ss := (bare_all n).2.1 σ ss
end

variable [Verification.Lang] [JHost] [Hold]
/-- What is so of the names of a function's variables. -/
structure Fit (R : String → Prop) (N : Flow.Names) : Prop where
  apart : ∀ x x' y t t', N.lookup x = some (y, t) → N.lookup x' = some (y, t') → x = x'
  clear : ∀ x y t, N.lookup x = some (y, t) → ¬ R y
/-- What a function is written with: `c` has the names and the types of all its variables. -/
structure Base (W : Dyn.W) (R : String → Prop) (c : Cx) : Prop where
  w : c.w = W
  ok : W.okTypes = true
  fit : Fit R c.vars
  unset : c.unset = []
  facts : c.facts = []
  nots : c.nots = []

variable [Dy] {wr : Wr} {how : How} {W : W} {R : String → Prop} {K : Calls} {M : Module} {c : Cx}

/-- What the shared proof is about, where a function is written with `c`. -/
abbrev Base.here (h : Base W R c) (M : Module) : Flow.Side Val := side W R M (Flow.Cx.fixed c) ⟨h.ok, h.w⟩
omit [Verification.Lang] [JHost] in
theorem Base.flow (h : Base W R c) : Flow.Base (h.here M) c := ⟨rfl, ⟨h.fit.apart, h.fit.clear⟩, nofun, h.unset, h.facts, h.nots⟩
omit [Verification.Lang] [JHost] in
theorem sames {cx hW} : ∀ {ts ws vs}, SameL W ts ws vs → Flow.Sames (side W R M cx hW) ts ws vs
  | [], _, _, h => by cases h; exact .nil
  | _ :: _, _, _, h => by cases h with | cons a b => exact .cons a (sames b)
omit [Verification.Lang] [JHost] in
theorem loops {cx hW} : Flow.Loops (side W R M cx hW) fun σ b v => Gives (loop · M σ b) v where
  done := fun ⟨n, h⟩ => once_gives (n := n + 1) (fun n => (up n).lp _ _) (by have h := h n (Nat.le_refl _); dsimp only at h; rw [loop, h]; rfl)
  again := fun {σ σ1 b r c A ρ} ⟨n, h⟩ hr hc hg => by
    refine ⟨σ1, ⟨fun _ _ => rfl, hc, hg⟩, fun v ⟨m, h'⟩ => ?_⟩
    have h := h (max n m) (by omega); have h' := h' (max n m) (by omega); dsimp only at h h'
    refine once_gives (n := max n m + 1) (fun n => (up n).lp _ _) ?_
    rw [loop, h]; rcases hr with rfl | rfl <;> exact h'
  run := fun a => ss_one ((Gives.map (k := Ctl.ret) a).succ fun _ => by rw [stmt])
/-- A function, where its calls and those of its callbacks do what they should. -/
theorem fn_ok (L : Laws wr W R K M) (hH : HowOk how W R K M) (hB : Base W R c) {n name f ts r g} (h : fn wr how n c name f ts r = some g) (hn : f.params.Nodup) {ws vs w} (hv : SameL W ts ws vs)
    (hr : DRuns K f ws w) : g.params.length = vs.length ∧ ∃ v, Gives (stmts · M ((g.params.map (·.1)).zip vs) g.body) (.ret v) ∧ Same W r w v :=
  (Flow.fn_ok loops (fun n => write_ok (ex_does L n)) (fun n => ⟨_, ex_does L n, rfl⟩) (flow_ok hH (hB.flow (M := M)).fit) hB.flow h hn (sames hv) hr).imp id fun h => h _ (.refl _)

/-! ## Files -/

/-- `W` where the functions have the names `fs`: each file has its own. -/
def _root_.Leanto.Backend.Dyn.W.names (W : Dyn.W) (fs : Table String) : Dyn.W := { W with fns := fs }
omit [Dy] [Verification.Lang] [JHost] in
/-- How a value is held isn't a matter of the functions' names. -/
theorem _root_.Leanto.Backend.Dyn.Same.at {W : Dyn.W} (fs) {t w v} (h : Same W t w v) : Same (W.names fs) t w v := by
  refine Same.rec (motive_1 := fun t w v _ => Same (W.names fs) t w v) (motive_2 := fun ts ws vs _ => SameL (W.names fs) ts ws vs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ a; exact .null a
  · intro _ _ _ _ _ _ _ _ a b c d _ e; exact .some a b c d e
  · intros; exact .nat
  · intros; exact .int
  · intros; exact .str
  · intro _ h; exact .chr h
  · intro _ _ h; exact .u h
  · intros; exact .bool
  · intros; exact .fn
  · intro _ _ _ _ h; exact .arr h
  · intro _ _ _ _ _ _ _ _ _ a b c _ _ d e; exact .cons a b c d e
  · intro _ _ _ _ _ _ _ a b c _ d; exact .boxed a b c d
  · intro _ _ _ _ _ _ a b c _ d; exact .pair a b c d
  · intro _ _ _ a b c; exact .enum a b c
  · intro _ _ _ _ _ _ a b c _ d; exact .struct a b c d
  · intro _ _ _ _ _ _ a b c _ d; exact .union a b c d
  · exact .nil
  · intro _ _ _ _ _ _ _ _ a b; exact .cons a b
omit [Verification.Lang] [JHost] [Dy] in
theorem _root_.Leanto.Backend.Dyn.SameL.at {W : Dyn.W} (fs) : ∀ {ts ws vs}, SameL W ts ws vs → SameL (W.names fs) ts ws vs
  | [], _, _, h => by cases h; exact .nil
  | _ :: _, _, _, h => by cases h with | cons a b => exact .cons (Same.at fs a) (b.at fs)

/-- What calls of the functions of the file give. -/
def CallOk (W : Dyn.W) (R : String → Prop) (K : Calls) (M : Module) : Prop :=
  ∀ f ws w g ts t vs, K f ws w → W.fns.lookup f = some g → W.sigs.lookup f = some (ts, t) → SameL W ts ws vs →
    R g ∧ (M.fns.find? (·.name == g)).isSome = true ∧ ∃ v, Gives (call · M g vs) v ∧ Same W t w v
/-- Checks of arguments that have the types `ts`, which are so. -/
def Passes (W : Dyn.W) (M : Module) (ps : List String) (ts : List Ty) (cs : List S) : Prop :=
  ∀ {ws vs}, SameL W ts ws vs → Gives (stmts · M (ps.zip vs) cs) (.next (ps.zip vs))
/-- What the check of the files says, where `Fs` has the names of the functions in each: a function of the proved program that a file names
is there, and after its checks it is the tree that `fn` writes, in the file that has it. -/
structure File (wr : Wr) (how : How) (W : Dyn.W) (R : String → Prop) (Fs : List (Table String)) (P : JProg) (M : Module) : Prop where
  fns : ∀ fs ∈ Fs, ∀ f fn' g ts t, P.lookup f = some fn' → fs.lookup f = some g → W.sigs.lookup f = some (ts, t) → R g ∧ fn'.params.Nodup ∧
    ∃ fs' ∈ Fs, ∃ c, Base (W.names fs') R c ∧ ∃ n tr gf cs b, fn wr how n c g fn' ts t = some tr ∧ M.fns.find? (·.name == g) = some gf ∧ gf.params.map (·.1) = tr.params.map (·.1) ∧
      gf.body = cs ++ b ∧ bareS b = tr.body ∧ Passes W M (gf.params.map (·.1)) ts cs
/-- Every call that goes `d` deep in the proved program gives the same in the file. -/
theorem calls_ok {P : JProg} {Fs} (hF : File wr how W R Fs P M) (L : ∀ fs K, CallOk (W.names fs) R K M → Laws wr (W.names fs) R K M)
    (hH : ∀ fs K, CallOk (W.names fs) R K M → HowOk how (W.names fs) R K M) : ∀ d, ∀ fs ∈ Fs, CallOk (W.names fs) R (Depth P d) M
  | 0, _, _ => fun _ _ _ _ _ _ _ h => h.elim
  | d + 1, fs, hfs => fun f ws w g ts t vs h hg hsig hv => by
    obtain ⟨fn', hP, hr⟩ := h
    obtain ⟨hR, hn, fs', hfs', c, hB, n, tr, gf, cs, b, h1, h2, h3, h4, h5, h6⟩ := hF.fns fs hfs f fn' g ts t hP hg hsig
    have ih := calls_ok hF L hH d fs' hfs'
    obtain ⟨hl, v, a, sv⟩ := fn_ok (L _ _ ih) (hH _ _ ih) hB h1 hn (SameL.at (W := W.names fs) fs' hv) hr
    refine ⟨hR, by rw [h2]; rfl, v, ?_, Same.at (W := W.names fs') fs sv⟩
    have a : Gives (stmts · M ((gf.params.map (·.1)).zip vs) gf.body) (.ret v) := by
      rw [h4]; refine ss_append (h6 (SameL.at (W := W.names fs) W.fns hv)) ?_
      rw [h3]; obtain ⟨m, hm⟩ := a
      exact ⟨m, fun i hi => by have := hm i hi; dsimp only at this ⊢; rw [← h5, bare_same] at this; exact this⟩
    have hl' : gf.params.length = vs.length := by rw [← hl]; simpa using congrArg List.length h3
    obtain ⟨m, hm⟩ := a
    refine ⟨m + 1, fun i hi => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hm := hm i (by omega); dsimp only at hm ⊢
    rw [call, h2]; dsimp only
    rw [ite_eq_right (by simp [hl']), hm]

/-! ## Checks, and the classes that make them -/

section
omit [Verification.Lang] [JHost] [Hold]
/-- A check of one of `ps`: `bad e t` says which statements only refuse an `e` that is no `t`. -/
def isCheck (bad : X → Ty → S → Bool) (ps : List (X × Ty)) (s : S) : Bool := ps.any fun (e, t) => bad e t s
theorem checks_pass {bad ps M σ} (hb : ∀ e t s, (e, t) ∈ ps → bad e t s = true → Gives (stmt · M σ s) (.next σ)) : ∀ {ss : List S}, ss.all (isCheck bad ps) = true → Gives (stmts · M σ ss) (.next σ)
  | [], _ => ss_nil
  | s :: ss, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨⟨e, t⟩, hm, h1⟩ := List.any_eq_true.1 h1
    exact ss_cons (hb e t _ hm h1) (checks_pass hb h2)
/-- One that refuses where a condition is so. -/
theorem check_if {M σ q a} (h : Evals M σ q (.bool false)) : Gives (stmt · M σ (.ifS q a [])) (.next σ) := st_if h (no_named h) ss_nil
theorem make_ok {M : Module} {t : String} {c : Cls} {vs us : List Val} (hc : M.cls t = some c) (hl : c.params.length = vs.length) (hi : EvalsL M (c.params.zip vs) (c.inits.map (·.2)) us)
    (hp : Gives (stmts · M [("self", .data t ((c.inits.map (·.1)).zip us))] c.checks) (.next [("self", .data t ((c.inits.map (·.1)).zip us))])) : Gives (make · M t vs) (.data t ((c.inits.map (·.1)).zip us)) := by
  obtain ⟨n, hn⟩ := hi; obtain ⟨m, hm⟩ := hp
  refine ⟨max n m + 1, fun i h => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hn := hn i (by omega); have hm := hm i (by omega); dsimp only at hn hm ⊢
  rw [make, hc, Option.bind_some, ite_eq_right (by simp [hl]), hn, Option.bind_some]
  dsimp only; rw [hm]
omit [Dy] in
/-- The names of a function's parameters have what it was given. -/
theorem at_zip : ∀ {ps : List String} {vs : List Val}, ps.Nodup → ∀ {p v}, (p, v) ∈ ps.zip vs → (ps.zip vs).lookup p = some v
  | q :: ps, u :: vs, hn, p, v, h => by
    simp only [List.nodup_cons] at hn
    simp only [List.zip_cons_cons] at h ⊢
    rcases List.mem_cons.1 h with e | h'
    · cases e; exact look_cons_eq
    · rw [look_cons_ne (by rintro rfl; exact hn.1 (List.of_mem_zip h').1)]; exact at_zip hn.2 h'
/-- Parameters under their own names give what they were given. -/
theorem ids_give {M : Module} {σ : Dyn.Env} : ∀ {ps : List String} {vs : List Val}, ps.length = vs.length → (∀ p v, (p, v) ∈ ps.zip vs → σ.lookup p = some v ∧ held v = some v) → EvalsL M σ (ps.map X.id) vs
  | [], [], _, _ => evl_nil
  | p :: ps, v :: vs, hl, h => by
    obtain ⟨a, b⟩ := h p v (.head _)
    exact evl_cons (ev_var a b) nofun (ids_give (Nat.succ.inj hl) fun p v hm => h p v (.tail _ hm))
end
end Leanto.Backend.Dyn.Tree
