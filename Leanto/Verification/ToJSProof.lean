import Leanto.Verification.ToJSStmt
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-!
# The generated JavaScript gives the core's value

`toJS_ok`: for every core program, if `toJS` gives a program and the core gives a value of a call,
the JavaScript program gives that value, held as its type says.
-/
namespace Leanto.Verification.ToJS
open Leanto.Verification Leanto.Core
variable [Lang] [JHost]
variable [LangOK]

variable {C : Cfg} {P : Prog} {JP : JProg}

/-- What a function's JavaScript does with its arguments: `body` runs to `w`. -/
def Runs (JP : JProg) (fn : JFn) (ws : List J) (w : J) : Prop :=
  if fn.loop then Loop JP (fn.params.zip ws) fn.body w else JSs JP (fn.params.zip ws) fn.body (.ret w)

/-- What `st` relies on about where the value goes. -/
def KOK (JP : JProg) (k : K) (u : List String) (jρ : JEnv) : Prop :=
  match k with
  | .asg x => x ∈ u
  | .ret none => True
  | .ret (some (g, ps)) => ps ⊆ u ∧ ps.Nodup ∧ Frame ps jρ ∧ ∃ fn, JP.lookup g = some fn ∧ fn.params = ps ∧ fn.loop = true

/-- What statements for the value `v` do: assign it, return it, or go round the loop with
parameters at which the function gives it. -/
def Does (D : Types) (JP : JProg) (k : K) (jρ : JEnv) (ss : List JS) (τ : Ty) (v : V) : Prop :=
  match k with
  | .asg x => ∃ w ρ', JSs JP jρ ss (.next ρ') ∧ pop jρ ρ' = jρ.set x w ∧ Rep D τ v w
  | .ret self => ∃ w, Rep D τ v w ∧ (JSs JP jρ ss (.ret w) ∨
      ∃ g ps fn ext ws, self = some (g, ps) ∧ JP.lookup g = some fn ∧ ws.length = ps.length ∧
        jρ.length ≤ ext.length + (ps.zip ws).length ∧ JSs JP jρ ss (.cont (ext ++ ps.zip ws)) ∧ Loop JP (ps.zip ws) fn.body w)

theorem KOK.push {k u jρ y w} (h : KOK JP k u jρ) (hy : y ∉ u) : KOK JP k (y :: u) ((y, w) :: jρ) := by
  match k, h with
  | .asg x, h => exact List.mem_cons_of_mem _ h
  | .ret none, _ => trivial
  | .ret (some (g, ps)), ⟨a, b, c, d⟩ =>
    exact ⟨fun _ h => List.mem_cons_of_mem _ (a h), b, c.push (fun h => hy (a h)), d⟩

theorem KOK.more {k u jρ} (L : List String) (h : KOK JP k u jρ) : KOK JP k (L ++ u) jρ := by
  match k, h with
  | .asg x, h => exact List.mem_append_right _ h
  | .ret none, _ => trivial
  | .ret (some (g, ps)), ⟨a, b⟩ => exact ⟨fun _ h => List.mem_append_right _ (a h), b⟩

/-- A statement that only names a value, before the rest. -/
theorem Does.push {D k u jρ y w ss ss' τ v} (hk : KOK JP k u jρ) (hy : y ∉ u) (h : Does D JP k ((y, w) :: jρ) ss τ v)
    (hs : ∀ o, JSs JP ((y, w) :: jρ) ss o → JSs JP jρ ss' o) : Does D JP k jρ ss' τ v := by
  match k, h with
  | .asg x, ⟨w', ρ', a, b, c⟩ =>
    refine ⟨w', ρ', hs _ a, ?_, c⟩
    have hne : x ≠ y := by rintro rfl; exact hy hk
    simp only [JEnv.set, hne, ite_false] at b
    exact pop_cons b (set_length _ _ _)
  | .ret _, ⟨w', a, b⟩ =>
    refine ⟨w', a, ?_⟩
    rcases b with b | ⟨g, ps, fn, ext, ws, a1, a2, a3, a4, a5, a6⟩
    · exact .inl (hs _ b)
    · exact .inr ⟨g, ps, fn, ext, ws, a1, a2, a3, by simp at a4 ⊢; omega, hs _ a5, a6⟩

/-- The statements a compound statement runs, when it is last. -/
theorem Does.sub {D k u jρ s b τ v} (hk : KOK JP k u jρ) (hsel : Sel JP jρ s b) (rest : List JS)
    (hr : rest = [] ∨ ∃ self, k = .ret self) (h : Does D JP k jρ b τ v) : Does D JP k jρ (s :: rest) τ v := by
  match k, h with
  | .asg x, ⟨w', ρ', a, b, c⟩ =>
    have : rest = [] := by rcases hr with h | ⟨_, h⟩; exact h; cases h
    subst this
    refine ⟨w', _, .subNext hsel a .nil, ?_, c⟩
    rw [b]; exact pop_same (set_length _ _ _)
  | .ret self, ⟨w', a, b⟩ =>
    refine ⟨w', a, ?_⟩
    rcases b with b | ⟨g, ps, fn, ext, ws, a1, a2, a3, a4, a5, a6⟩
    · exact .inl (.subRet hsel b)
    · subst a1
      obtain ⟨_, _, ⟨e0, cur, rfl, hc, _⟩, _⟩ := hk
      obtain ⟨ext', x, y, _⟩ := pop_append (ρ := e0 ++ ps.zip cur) (ext := ext) (base := ps.zip ws) (by simp [a3, hc]) a4
      refine .inr ⟨g, ps, fn, ext', ws, rfl, a2, a3, by omega, ?_, a6⟩
      rw [← x]; exact .subCont hsel a5

theorem Does.skip {D k jρ c a b ss τ v} (hc : JEv JP jρ c (.bool false)) (hb : b = [])
    (h : Does D JP k jρ ss τ v) : Does D JP k jρ (.ifS c a b :: ss) τ v := by
  subst hb
  have key : ∀ o, JSs JP jρ ss o → JSs JP jρ (.ifS c a [] :: ss) o := by
    intro o ho
    exact .subNext (b := []) (.ifS (t := false) hc) .nil (by rw [pop_self]; exact ho)
  match k, h with
  | .asg x, ⟨w', ρ', a, b, c⟩ => exact ⟨w', ρ', key _ a, b, c⟩
  | .ret self, ⟨w', a, b⟩ =>
    refine ⟨w', a, ?_⟩
    rcases b with b | ⟨g, ps, fn, ext, ws, a1, a2, a3, a4, a5, a6⟩
    · exact .inl (key _ b)
    · exact .inr ⟨g, ps, fn, ext, ws, a1, a2, a3, a4, key _ a5, a6⟩

theorem fin_ok {D k u jρ j w τ v} (h : Evals JP u jρ j w) (hr : Rep D τ v w) : Does D JP k jρ [fin k j] τ v := by
  match k with
  | .asg x => exact ⟨w, _, .set (h _ Agree.refl) .nil, pop_same (set_length _ _ _), hr⟩
  | .ret _ => exact ⟨w, hr, .inl (.ret (h _ Agree.refl))⟩

/-- `bindC`: the value of `a` is named, or read where it is, for the rest. -/
theorem bindC_ok {D k fns u jρ x r blk body ss τ va v} (hk : KOK JP k u jρ) (h : bindC fns u x r blk body = some (ss, τ))
    (hr : ∀ j t, r = some (j, t) → ∃ w, Evals JP u jρ j w ∧ Rep D t va w)
    (hb : ∀ y s t, y ∉ u → blk (y :: u) y = some (s, t) → Does D JP (.asg y) ((y, .undef) :: jρ) s t va)
    (hc : ∀ u' jρ' j t w ss τ, u ⊆ u' → Agree u jρ jρ' → KOK JP k u' jρ' → body u' j t = some (ss, τ) → Evals JP u' jρ' j w →
      Rep D t va w → Does D JP k jρ' ss τ v) : Does D JP k jρ ss τ v := by
  unfold bindC at h
  split at h
  · rename_i j t
    obtain ⟨w, h1, h2⟩ := hr j t rfl
    split at h
    · exact hc u jρ j t w ss τ (fun _ h => h) Agree.refl hk h h1 h2
    · simp only at h
      split at h
      · cases h
      · rename_i hf
        generalize fresh fns u x = y at *
        have hy : y ∉ u := not_taken hf
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨ss', t'⟩, h, e⟩ := h
        cases e
        have hv : Evals JP (y :: u) ((y, w) :: jρ) (.var y) w := by
          intro ρ' ha; exact .var (by rw [← ha y List.mem_cons_self]; simp [List.lookup])
        exact (hc (y :: u) ((y, w) :: jρ) (.var y) t w ss' _ (fun _ h => List.mem_cons_of_mem _ h) (Agree.push hy) (hk.push hy) h hv h2).push
          hk hy fun o ho => .const (h1 _ Agree.refl) ho
  · simp only at h
    split at h
    · cases h
    · rename_i hf
      generalize fresh fns u x = y at *
      have hy : y ∉ u := not_taken hf
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨s, t⟩, h1, ⟨ss', t'⟩, h2, e⟩ := h
      cases e
      obtain ⟨w, ρ', a, b, c⟩ := hb y s t hy h1
      simp only [JEnv.set, ite_true] at b
      have hv : Evals JP (declares s ++ y :: u) ((y, w) :: jρ) (.var y) w := by
        intro ρ' ha; exact .var (by rw [← ha y (List.mem_append_right _ List.mem_cons_self)]; simp [List.lookup])
      refine (hc (declares s ++ y :: u) ((y, w) :: jρ) (.var y) t w ss' _ (fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h)) (Agree.push hy)
        ((hk.push hy).more _) h2 hv c).push
        hk hy fun o ho => .decl (.subNext .block a ?_)
      rw [b]; exact ho

/-! ## Arms of a switch -/

theorem arms_ok {s k u σ j} : ∀ n cs arms as t, arms' C n k u σ s cs arms j = some (as, t) →
    as.map (·.1) = cs.map (·.1) ∧ as ≠ [] ∧
    ∀ (i : Nat) c fs xs b, cs[i]? = some (c, fs) → arms[i]? = some (xs, b) →
      ∃ a m, as[i]? = some (c, a) ∧ xs.length = fs.length ∧ st C m k u (armSub s j 0 xs fs ++ σ) b = some (a, t) := by
  intro n
  induction n with
  | zero => intro cs arms as t h; simp [arms'] at h
  | succ n ih =>
    intro cs arms as t h
    match cs, arms with
    | [], _ => simp [arms'] at h
    | _ :: _, [] => simp [arms'] at h
    | (c, fs) :: cs, (xs, b) :: arms =>
      simp only [arms'] at h
      split at h
      · rename_i hl
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨a, t'⟩, h1, h⟩ := h
        split at h
        · rename_i he
          simp only [Bool.and_eq_true, List.isEmpty_iff] at he
          obtain ⟨rfl, rfl⟩ := he
          cases h
          refine ⟨rfl, by simp, ?_⟩
          intro i c' fs' xs' b' hc ha
          match i with
          | 0 => simp at hc ha; obtain ⟨rfl, rfl⟩ := hc; obtain ⟨rfl, rfl⟩ := ha; exact ⟨a, n, rfl, hl, h1⟩
          | i + 1 => simp at hc
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨⟨as', t''⟩, h2, h⟩ := h
          split at h
          · subst_vars; cases h
            obtain ⟨p, _, q⟩ := ih cs arms as' _ h2
            refine ⟨by simp [p], by simp, ?_⟩
            intro i c' fs' xs' b' hc ha
            match i with
            | 0 => simp at hc ha; obtain ⟨rfl, rfl⟩ := hc; obtain ⟨rfl, rfl⟩ := ha; exact ⟨a, n, rfl, hl, h1⟩
            | i + 1 => simp at hc ha; simpa using q i c' fs' xs' b' hc ha
          · cases h
      · cases h

/-- Choosing by name among all but the last, or else the last, is choosing by index. -/
theorem pick_ok {β} {as : List (String × β)} {c l : String} {a last : β} (hn : (as.map (·.1)).Nodup) {i : Nat}
    (hi : as[i]? = some (c, a)) (hl : as.getLast? = some (l, last)) : (as.dropLast.lookup c).getD last = a := by
  induction as generalizing i with
  | nil => simp at hi
  | cons q as ih =>
    obtain ⟨q1, q2⟩ := q
    cases as with
    | nil =>
      match i with
      | 0 => simp at hi hl; simp [hi.2, ← hl.2]
      | i + 1 => simp at hi
    | cons r as =>
      simp only [List.map_cons, List.nodup_cons] at hn
      rw [List.dropLast_cons_of_ne_nil (by simp)]
      match i with
      | 0 => simp at hi; simp [List.lookup, hi.1, hi.2]
      | i + 1 =>
        simp only [List.getElem?_cons_succ] at hi
        have hne : (c == q1) = false := by
          simp; rintro rfl
          have : c ∈ ((r :: as).map (·.1)) := List.mem_map_of_mem (f := (·.1)) (List.mem_of_getElem? hi)
          exact hn.1 (by simpa using this)
        simp only [List.lookup, hne]
        exact ih (by simpa using hn.2) hi (by simpa [List.getLast?_cons_cons] using hl)

/-! ## The main induction -/

/-- The program's functions are their JavaScript. -/
def ProgOK (C : Cfg) (P : Prog) (JP : JProg) : Prop :=
  ∀ f ps b, P.lookup f = some (ps, b) → ∃ fn fuel, JP.lookup f = some fn ∧ fnJS C fuel f ps b = some fn

/-- What holds of a term whose value is `v`. -/
def Good (C : Cfg) (JP : JProg) (ρ : Env) (e : E) (v : V) : Prop :=
  (∀ n u σ jρ j τ, ex C n σ e = some (j, τ) → EnvOK C.D JP u σ ρ jρ → ∃ w, Evals JP u jρ j w ∧ Rep C.D τ v w) ∧
  (∀ n k u σ jρ ss τ, st C n k u σ e = some (ss, τ) → EnvOK C.D JP u σ ρ jρ → KOK JP k u jρ → Does C.D JP k jρ ss τ v)
def Goods (C : Cfg) (JP : JProg) (ρ : Env) (es : List E) (vs : List V) : Prop :=
  ∀ n u σ jρ js ts, exs C n σ es = some (js, ts) → EnvOK C.D JP u σ ρ jρ → ∃ ws, Evalss JP u jρ js ws ∧ RepL C.D ts vs ws

/-- A term that is only written as an expression. -/
theorem good_of_ex {ρ e v} (h : ∀ n u σ jρ j τ, ex C n σ e = some (j, τ) → EnvOK C.D JP u σ ρ jρ → ∃ w, Evals JP u jρ j w ∧ Rep C.D τ v w)
    (hs : ∀ n k u σ, st C (n + 1) k u σ e = (ex C n σ e).map fun (j, t) => ([fin k j], t)) : Good C JP ρ e v := by
  refine ⟨h, ?_⟩
  intro n k u σ jρ ss τ hst he _
  cases n with
  | zero => simp [st] at hst
  | succ n =>
    rw [hs] at hst
    simp only [Option.map_eq_some_iff] at hst
    obtain ⟨⟨j, t⟩, h1, h2⟩ := hst
    cases h2
    obtain ⟨w, a, b⟩ := h n u σ jρ j _ h1 he
    exact fin_ok a b

theorem env_params {D} : ∀ {ps : List String} {ts vs ws}, RepL D ts vs ws → ps.length = ts.length → ∀ {x j τ},
    (ps.zip ((ps.map JE.var).zip ts)).lookup x = some (j, τ) → j = .var x ∧
      ∃ v w, (ps.zip vs).lookup x = some v ∧ (ps.zip ws).lookup x = some w ∧ Rep D τ v w := by
  intro ps
  induction ps with
  | nil => intro ts vs ws _ _ x j τ h; simp at h
  | cons p ps ih =>
    intro ts vs ws hr hl x j τ h
    cases hr with
    | nil => simp at hl
    | cons h1 h2 =>
      simp only [List.map_cons, List.zip_cons_cons, List.lookup] at h ⊢
      split at h
      · rename_i he; cases h; have : x = p := by simpa using he
        subst this; exact ⟨rfl, _, _, rfl, rfl, h1⟩
      · exact ih h2 (by simpa using hl) h

theorem lookup_zip_none {α} {x : String} : ∀ {ps : List String} {vs : List α}, x ∉ ps → (ps.zip vs).lookup x = none := by
  intro ps
  induction ps with
  | nil => intro _ _; rfl
  | cons p ps ih =>
    intro vs hn
    cases vs with
    | nil => rfl
    | cons _ vs =>
      simp at hn
      have e : (x == p) = false := by simpa using hn.1
      simp [List.lookup, e, ih hn.2]

/-- A function's body at its arguments, from what holds of its code. -/
theorem runs_ok {f ps b fn fuel vs ws v ts r}
    (hS : C.sig f = some (ts, r)) (hf : JP.lookup f = some fn) (hfn : fnJS C fuel f ps b = some fn)
    (hb : Good C JP (ps.zip vs) b v) (hr : RepL C.D ts vs ws) : fn.params.length = ws.length ∧ fn.params = ps ∧ ∃ w, Runs JP fn ws w ∧ Rep C.D r v w := by
  unfold fnJS at hfn
  simp only [hS, Option.bind_eq_bind, Option.bind_some] at hfn
  split at hfn
  · rename_i hl
    simp only [Option.bind_eq_some_iff] at hfn
    obtain ⟨⟨ss, t⟩, h1, h2⟩ := hfn
    split at h2
    · subst_vars; cases h2
      have hlen := hr.length
      have hpw : ws.length = ps.length := by omega
      have henv : EnvOK C.D JP ps (ps.zip ((ps.map JE.var).zip ts)) (ps.zip vs) (ps.zip ws) := by
        intro x j τ hx
        obtain ⟨rfl, v', w', a, b, c⟩ := env_params hr hl.1 hx
        refine ⟨v', w', a, ?_, c⟩
        intro ρ' ha
        have hxp : x ∈ ps := by
          apply Classical.byContradiction; intro hn
          have : (ps.zip vs).lookup x = none := by
            exact lookup_zip_none hn
          rw [this] at a; cases a
        exact .var (by rw [← ha x hxp]; exact b)
      refine ⟨hpw.symm, rfl, ?_⟩
      by_cases hlp : tailOf f fuel b = true
      · simp only [hlp, ite_true] at h1 hf
        have hk : KOK JP (.ret (some (f, ps))) ps (ps.zip ws) :=
          ⟨List.Subset.refl _, hl.2, ⟨[], ws, rfl, hpw, by simp⟩, _, hf, rfl, rfl⟩
        obtain ⟨w, hw, h⟩ := hb.2 _ _ _ _ _ _ _ h1 henv hk
        refine ⟨w, ?_, hw⟩
        simp only [Runs, hlp, ite_true]
        rcases h with h | ⟨g, ps', fn', ext, ws', a1, a2, a3, a4, a5, a6⟩
        · exact .done h
        · cases a1; rw [hf] at a2; cases a2
          refine .again a5 ?_
          have : pop (ps.zip ws) (ext ++ ps.zip ws') = ps.zip ws' := by
            simp [pop, hpw, a3]
          rw [this]; exact a6
      · simp only [hlp, ite_false, Bool.false_eq_true] at h1 hf
        obtain ⟨w, hw, h⟩ := hb.2 _ _ _ _ _ _ _ h1 henv trivial
        refine ⟨w, ?_, hw⟩
        simp only [Runs, hlp, ite_false, Bool.false_eq_true]
        rcases h with h | ⟨g, ps', fn', ext, ws', a1, _⟩
        · exact h
        · cases a1
    · cases h2
  · cases hfn

/-- A value of a one- or many-armed type, and the arm it takes. -/
theorem case_parts {D l d t vs w τ} (hd : D.get l = some d) (hτ : τ = .data l) (h : Rep D τ (.con t vs) w) :
    ∃ c fs js, d.ctors[t]? = some (c, fs) ∧ RepL D (fs.map (·.2)) vs js ∧ w = build d.shape t c (fs.map (·.1)) js := by
  subst hτ
  cases h with
  | data h1 h2 h3 => rw [hd] at h1; cases h1; exact ⟨_, _, _, h2, h3, rfl⟩

theorem plain_ok {ρ e v n k u σ jρ ss τ}
    (h : ∀ n u σ jρ j τ, ex C n σ e = some (j, τ) → EnvOK C.D JP u σ ρ jρ → ∃ w, Evals JP u jρ j w ∧ Rep C.D τ v w)
    (hst : (ex C n σ e).map (fun (j, t) => ([fin k j], t)) = some (ss, τ)) (he : EnvOK C.D JP u σ ρ jρ) : Does C.D JP k jρ ss τ v := by
  simp only [Option.map_eq_some_iff] at hst
  obtain ⟨⟨j, t⟩, h1, h2⟩ := hst
  cases h2
  obtain ⟨w, a, b⟩ := h n u σ jρ j _ h1 he
  exact fin_ok a b

theorem case_ex (hT : C.TypesOK) (hD : WF C.D) {ρ l s t vs arms xs b v} (h1 : Good C JP ρ s (.con t vs)) (ha : arms[t]? = some (xs, b))
    (_hx : xs.length = vs.length) (hb : Good C JP (xs.zip vs ++ ρ) b v) :
    ∀ n u σ jρ j τ, ex C n σ (.case l s arms) = some (j, τ) → EnvOK C.D JP u σ ρ jρ → ∃ w, Evals JP u jρ j w ∧ Rep C.D τ v w := by
  intro n u σ jρ j τ h he
  cases n with
  | zero => simp [ex] at h
  | succ n =>
    simp only [ex, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, ⟨js, ts⟩, hs, h⟩ := h
    replace hd := Cfg.ty_ok hT hd
    split at h
    · rename_i hts
      obtain ⟨ws, hw, hr⟩ := h1.1 _ _ _ _ _ _ hs he
      obtain ⟨c, fs, jv, hc, hl, rfl⟩ := case_parts hd hts hr
      have hok := hD _ _ hd
      split at h
      · -- one arm
        rename_i c' fs' xs' b' hcs
        rw [hcs] at hc
        match t, hc, ha with
        | 0, hc, ha =>
          simp at hc ha; obtain ⟨rfl, rfl⟩ := hc; obtain ⟨rfl, rfl⟩ := ha
          split at h
          · rename_i hp
            exact hb.1 _ _ _ _ _ _ h (arm_env hok hd (by simp [hcs]) hl hw he hp.2)
          · cases h
        | t + 1, hc, _ => simp at hc
      · -- two arms
        rename_i c0 fs0 c1 fs1 xs0 b0 xs1 b1 hcs
        split at h
        · rename_i hp
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨⟨j0, t0⟩, h0, ⟨j1, t1⟩, h1', k, hk, h⟩ := h
          split at h
          · rename_i ht
            obtain ⟨ht, -⟩ := ht
            subst ht; cases h
            have hfirst : ∀ ρ', Agree u jρ ρ' → JEv JP ρ' k (.bool (t == 0)) :=
              fun ρ' ha' => first_ok hD hd hc hl hcs (hw ρ' ha') hk mkNot_ok
            have hc' := hc
            rw [hcs] at hc'
            match t, hc', ha with
            | 0, hc', ha =>
              simp at hc' ha; obtain ⟨rfl, rfl⟩ := hc'; obtain ⟨rfl, rfl⟩ := ha
              obtain ⟨w, hw', hr'⟩ := hb.1 _ _ _ _ _ _ h0 (arm_env hok hd hc hl hw he hp.2.1)
              refine ⟨w, ?_, hr'⟩
              intro ρ' ha'
              unfold choice
              split
              · rename_i hbs
                have := hw ρ' ha'
                rw [hbs] at this
                exact mkCond_ok (t := false) this (hw' ρ' ha')
              · exact mkCond_ok (t := true) (hfirst ρ' ha') (hw' ρ' ha')
            | 1, hc', ha =>
              simp at hc' ha; obtain ⟨rfl, rfl⟩ := hc'; obtain ⟨rfl, rfl⟩ := ha
              obtain ⟨w, hw', hr'⟩ := hb.1 _ _ _ _ _ _ h1' (arm_env hok hd hc hl hw he hp.2.2)
              refine ⟨w, ?_, hr'⟩
              intro ρ' ha'
              unfold choice
              split
              · rename_i hbs
                have := hw ρ' ha'
                rw [hbs] at this
                exact mkCond_ok (t := true) this (hw' ρ' ha')
              · exact mkCond_ok (t := false) (hfirst ρ' ha') (hw' ρ' ha')
            | t + 2, hc', _ => simp at hc'
          · cases h
        · cases h
      · cases h
    · cases h

/-- The statements of a `case` once its value can be read at `j`. -/
theorem go_ok (hD : WF C.D) {ρ l d t vs v n k u σ jρ j τj ss τ} {arms : List (List String × E)} {xs : List String} {b : E} (hd : C.D.get l = some d) (ha : arms[t]? = some (xs, b))
    (hb : Good C JP (xs.zip vs ++ ρ) b v) {w : J} (hw : Evals JP u jρ j w) (hr : Rep C.D τj (.con t vs) w)
    (he : EnvOK C.D JP u σ ρ jρ) (hk : KOK JP k u jρ)
    (h : (if τj = .data l then
          match d.ctors, arms with
          | [(_, fs)], [(xs, b)] =>
            if xs.length = fs.length then st C n k u (armSub d.shape j 0 xs fs ++ σ) b else none
          | [(c0, fs0), (_, fs1)], [(xs0, b0), (xs1, b1)] =>
            if xs0.length = fs0.length ∧ xs1.length = fs1.length then do
              let (a0, t0) ← st C n k u (armSub d.shape j 0 xs0 fs0 ++ σ) b0
              let (a1, t1) ← st C n k u (armSub d.shape j 0 xs1 fs1 ++ σ) b1
              let c ← isFirst d.shape c0 j
              if t0 = t1 then
                -- (one of them is never run)
                if always true c then some (a0, t0) else if always false c then some (a1, t0) else
                match k with
                | .ret _ => if a0.length ≤ a1.length then some (.ifS c a0 [] :: a1, t0) else some (.ifS (mkNot c) a1 [] :: a0, t0)
                | .asg _ => some ([.ifS c a0 a1], t0)
              else none
            else none
          | cs, _ => do
            let (as, t) ← arms' C n k u σ d.shape cs arms j
            let key ← keyE d.shape j
            let (_, last) ← as.getLast?
            some ([.switch key as.dropLast last], t)
        else none : Option (List JS × Ty)) = some (ss, τ)) : Does C.D JP k jρ ss τ v := by
  split at h
  · rename_i hts
    obtain ⟨c, fs, jv, hc, hl, rfl⟩ := case_parts hd hts hr
    have hok := hD _ _ hd
    split at h
    · rename_i c' fs' xs' b' hcs
      rw [hcs] at hc
      match t, hc, ha with
      | 0, hc, ha =>
        simp at hc ha; obtain ⟨rfl, rfl⟩ := hc; obtain ⟨rfl, rfl⟩ := ha
        split at h
        · rename_i hp
          exact hb.2 _ _ _ _ _ _ _ h (arm_env hok hd (by simp [hcs]) hl hw he hp) hk
        · cases h
      | t + 1, hc, _ => simp at hc
    · rename_i c0 fs0 c1 fs1 xs0 b0 xs1 b1 hcs
      split at h
      · rename_i hp
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨a0, t0⟩, h0, ⟨a1, t1⟩, h1', q, hq, h⟩ := h
        split at h
        · subst_vars
          have hfirst : JEv JP jρ q (.bool (t == 0)) := first_ok hD hd hc hl hcs (hw jρ Agree.refl) hq mkNot_ok
          have hc' := hc
          rw [hcs] at hc'
          match t, hc', ha with
          | 0, hc', ha =>
            simp at hc' ha; obtain ⟨rfl, rfl⟩ := hc'; obtain ⟨rfl, rfl⟩ := ha
            have hdo := hb.2 _ _ _ _ _ _ _ h0 (arm_env hok hd hc hl hw he hp.1) hk
            split at h
            · cases h; exact hdo
            split at h
            · rename_i hh; exact absurd (always_ok hh hfirst) (by decide)
            split at h
            · split at h
              · cases h; exact hdo.sub hk (.ifS (t := true) hfirst) _ (.inr ⟨_, rfl⟩)
              · cases h; exact hdo.skip (mkNot_ok hfirst) rfl
            · cases h; exact hdo.sub hk (.ifS (t := true) hfirst) _ (.inl rfl)
          | 1, hc', ha =>
            simp at hc' ha; obtain ⟨rfl, rfl⟩ := hc'; obtain ⟨rfl, rfl⟩ := ha
            have hdo := hb.2 _ _ _ _ _ _ _ h1' (arm_env hok hd hc hl hw he hp.2) hk
            split at h
            · rename_i hh; exact absurd (always_ok hh hfirst) (by decide)
            split at h
            · cases h; exact hdo
            split at h
            · split at h
              · cases h; exact hdo.skip hfirst rfl
              · cases h; exact hdo.sub hk (.ifS (t := true) (mkNot_ok hfirst)) _ (.inr ⟨_, rfl⟩)
            · cases h; exact hdo.sub hk (.ifS (t := false) hfirst) _ (.inl rfl)
          | t + 2, hc', _ => simp at hc'
        · cases h
      · cases h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨as, t'⟩, h1, key, hkey, ⟨ln, last⟩, hlast, h⟩ := h
      cases h
      obtain ⟨hnames, _, hall⟩ := arms_ok _ _ _ _ _ h1
      obtain ⟨a, m, hai, hxl, hst⟩ := hall t c fs xs b hc ha
      have hdo := hb.2 _ _ _ _ _ _ _ hst (arm_env hok hd hc hl hw he hxl) hk
      have hnd : (as.map (·.1)).Nodup := by
        rw [hnames]
        have := hok; unfold okShape at this; simp only [Bool.and_eq_true] at this; simpa using this.1.1
      have hkv : JEv JP jρ key (.str c) := by
        have hj := hw jρ Agree.refl
        cases hsh : d.shape <;> rw [hsh] at hkey hj <;> simp only [keyE, Option.some.injEq, reduceCtorEq] at hkey
        · subst hkey; exact hj
        · subst hkey; exact .mem hj (by simp [build, List.lookup])
      have hsel := Sel.switch (cs := as.dropLast) (d := last) hkv
      rw [pick_ok hnd hai hlast] at hsel
      exact hdo.sub hk hsel _ (.inl rfl)
  · cases h

theorem case_st (hT : C.TypesOK) (hD : WF C.D) {ρ l s t vs v} {arms : List (List String × E)} {xs : List String} {b : E} (h1 : Good C JP ρ s (.con t vs)) (ha : arms[t]? = some (xs, b))
    (hx : xs.length = vs.length) (hb : Good C JP (xs.zip vs ++ ρ) b v) : Good C JP ρ (.case l s arms) v := by
  have hex := case_ex (C := C) (JP := JP) (l := l) hT hD h1 ha hx hb
  refine ⟨hex, ?_⟩
  intro n k u σ jρ ss τ h he hk
  cases n with
  | zero => simp [st] at h
  | succ n =>
    simp only [st] at h
    split at h
    · exact plain_ok hex h he
    · simp only [Option.bind_eq_bind] at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨d, hd, h⟩ := h
      replace hd := Cfg.ty_ok hT hd
      split at h
      · split at h
        · rename_i j t' hs
          obtain ⟨w, hw, hr⟩ := h1.1 _ _ _ _ _ _ hs he
          exact go_ok hD hd ha hb hw hr he hk h
        · refine bindC_ok (va := .con t vs) hk h (by simp) ?_ ?_
          · intro y s' t' hy hs
            exact h1.2 _ _ _ _ _ _ _ hs (he.mono (fun _ h => List.mem_cons_of_mem _ h) (Agree.push hy)) List.mem_cons_self
          · intro u' jρ' j t' w ss τ hu hag hk' h hw hr
            exact go_ok hD hd ha hb hw hr (he.mono hu hag) hk' h
      · refine bindC_ok (va := .con t vs) hk h ?_ ?_ ?_
        · intro j t' hs; exact h1.1 _ _ _ _ _ _ hs he
        · intro y s' t' hy hs
          exact h1.2 _ _ _ _ _ _ _ hs (he.mono (fun _ h => List.mem_cons_of_mem _ h) (Agree.push hy)) List.mem_cons_self
        · intro u' jρ' j t' w ss τ hu hag hk' h hw hr
          exact go_ok hD hd ha hb hw hr (he.mono hu hag) hk' h

theorem call_ok (hP : ProgOK C P JP) {ρ f es vs ps b v} (h1 : Goods C JP ρ es vs) (hf : P.lookup f = some (ps, b))
    (hb : Good C JP (ps.zip vs) b v) : Good C JP ρ (.call f es) v := by
  obtain ⟨fn, fuel, hfn, hjs⟩ := hP f ps b hf
  have hex : ∀ n u σ jρ j τ, ex C n σ (.call f es) = some (j, τ) → EnvOK C.D JP u σ ρ jρ → ∃ w, Evals JP u jρ j w ∧ Rep C.D τ v w := by
    intro n u σ jρ j τ h he
    cases n with
    | zero => simp [ex] at h
    | succ n =>
      simp only [ex, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨pts, r⟩, hS, ⟨js, ts⟩, hs, h⟩ := h
      split at h
      · subst_vars; cases h
        obtain ⟨ws, hw, hr⟩ := h1 _ _ _ _ _ _ hs he
        obtain ⟨hl, _, w, hrun, hrep⟩ := runs_ok hS hfn hjs hb hr
        refine ⟨w, ?_, hrep⟩
        intro ρ' ha'
        unfold Runs at hrun
        split at hrun
        · exact .callLoop (hw ρ' ha') hfn hl ‹_› hrun
        · exact .call (hw ρ' ha') hfn hl (by cases hh : fn.loop <;> simp_all) hrun
      · cases h
  refine ⟨hex, ?_⟩
  intro n k u σ jρ ss τ h he hk
  cases n with
  | zero => simp [st] at h
  | succ n =>
    simp only [st] at h
    split at h
    · rename_i g ps'
      split at h
      · rename_i hfg; subst hfg
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨pts, r⟩, hS, ⟨js, ts⟩, hs, h⟩ := h
        split at h
        · rename_i hcond
          obtain ⟨rfl, hlen⟩ := hcond
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨ss', h, e⟩ := h
          cases e
          obtain ⟨ws, hw, hr⟩ := h1 _ _ _ _ _ _ hs he
          obtain ⟨hl, hpe, w, hrun, hrep⟩ := runs_ok hS hfn hjs hb hr
          obtain ⟨hpu, hnd, hfr, fn', hfn', hpe', hloop⟩ := hk
          rw [hfn] at hfn'; cases hfn'
          rw [hpe] at hpe'; subst hpe'
          have hlen : js.length = ps.length := hlen
          have hwl : ws.length = ps.length := by rw [← hl, hpe]
          have hT : ∀ p ∈ ps, (ps.zip ws).lookup p = some (((ps.zip ws).lookup p).getD .null) := by
            intro p hp; obtain ⟨v, hv⟩ := zip_lookup_some hwl hp; simp [hv]
          have hev : ∀ q ∈ ps.zip js, Evals JP u jρ q.2 (((ps.zip ws).lookup q.1).getD .null) := by
            intro q hq ρ' ha'
            have hjl := hw ρ' ha'
            obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
            rw [List.getElem?_zip_eq_some] at hi
            have hlt := (List.getElem?_eq_some_iff.mp hi.1).1
            have hwi : ws[i]? = some ws[i] := List.getElem?_eq_getElem (by omega)
            rw [lookup_zip hnd hi.1 hwi]
            have : ∀ {js : List JE} {ws : List J}, JEvs JP ρ' js ws → ∀ {i : Nat} {j w}, js[i]? = some j → ws[i]? = some w → JEv JP ρ' j w := by
              intro js
              induction js with
              | nil => intro _ _ i _ _ h; simp at h
              | cons a js ih =>
                intro ws h i j w h1 h2
                cases h with
                | cons h3 h4 =>
                  cases i with
                  | zero => simp at h1 h2; subst h1 h2; exact h3
                  | succ i => exact ih h4 (by simpa using h1) (by simpa using h2)
            exact this hjl hi.2 hwi
          have hkeys : (ps.zip js).map (·.1) = ps := List.map_fst_zip (by omega)
          obtain ⟨ρ', a, ⟨ext, cur, rfl, hcl, hdis⟩, c, e⟩ := assigns_ok (JP := JP) (T := fun p => ((ps.zip ws).lookup p).getD .null)
            (ps.zip js) u [] jρ ss h hfr hpu (by rw [hkeys]; exact hnd)
            (fun q hq => ⟨(List.of_mem_zip hq).1, by simp⟩) hev (by simp) (by intro p hp _ hn; rw [hkeys] at hn; exact absurd hp hn)
          have : cur = ws := by
            refine zip_eq hnd hcl hwl ?_
            intro p hp
            rw [hT p hp, ← e p hp, lookup_append_right (hdis p hp)]
          subst this
          refine ⟨w, hrep, .inr ⟨f, ps, fn, ext, cur, rfl, hfn, hwl, by simpa using c, a, ?_⟩⟩
          simp only [Runs, hloop, ite_true, hpe] at hrun
          exact hrun
        · cases h
      · exact plain_ok hex h he
    · exact plain_ok hex h he

theorem main [Oracle] (hT : C.TypesOK) (hD : WF C.D) (hh : HostOK C.D) (hP : ProgOK C P JP) {ρ e v} (h : Ev P ρ e v) : Good C JP ρ e v := by
  induction h using Ev.rec (motive_2 := fun ρ es vs _ => Goods C JP ρ es vs) with
  | var hx =>
    refine good_of_ex ?_ (fun _ _ _ _ => rfl)
    intro n u σ jρ j τ h he
    cases n with
    | zero => simp [ex] at h
    | succ n =>
      simp only [ex] at h
      obtain ⟨v', w, a, b, c⟩ := he _ _ _ h
      rw [hx] at a; cases a; exact ⟨w, b, c⟩
  | @lit ρ v =>
    refine good_of_ex ?_ (fun _ _ _ _ => rfl)
    intro n u σ jρ j τ h he
    cases n with
    | zero => simp [ex] at h
    | succ n =>
      simp only [ex] at h
      cases v <;> simp only [litE, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
      · obtain ⟨rfl, rfl⟩ := h; exact ⟨_, fun _ _ => .big, .nat⟩
      · obtain ⟨rfl, rfl⟩ := h; exact ⟨_, fun _ _ => .str, .str⟩
      · obtain ⟨rfl, rfl⟩ := h; exact ⟨_, fun _ _ => .big, .int⟩
  | @let_ ρ x a b va w _ _ iha ihb =>
    constructor
    · intro n u σ jρ j τ h he
      cases n with
      | zero => simp [ex] at h
      | succ n =>
        simp only [ex, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨ja, ta⟩, h1, h⟩ := h
        split at h
        · obtain ⟨wa, hw, hr⟩ := iha.1 _ _ _ _ _ _ h1 he
          exact ihb.1 _ _ _ _ _ _ h (he.cons hw hr)
        · cases h
    · intro n k u σ jρ ss τ h he hk
      cases n with
      | zero => simp [st] at h
      | succ n =>
        simp only [st] at h
        refine bindC_ok (va := va) hk h ?_ ?_ ?_
        · intro j t hs; exact iha.1 _ _ _ _ _ _ hs he
        · intro y s' t' hy hs
          exact iha.2 _ _ _ _ _ _ _ hs (he.mono (fun _ h => List.mem_cons_of_mem _ h) (Agree.push hy)) List.mem_cons_self
        · intro u' jρ' j t' w ss τ hu hag hk' h hw hr
          exact ihb.2 _ _ _ _ _ _ _ h ((he.mono hu hag).cons hw hr) hk'
  | con hes ih =>
    refine good_of_ex ?_ (fun _ _ _ _ => rfl)
    intro n u σ jρ j τ h he
    cases n with
    | zero => simp [ex] at h
    | succ n =>
      simp only [ex, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨d, hd, ⟨c, fs⟩, hc, ⟨js, ts⟩, hs, h⟩ := h
      replace hd := Cfg.ty_ok hT hd
      split at h
      · rename_i hts; simp only at hts; subst hts; cases h
        obtain ⟨ws, hw, hr⟩ := ih _ _ _ _ _ _ hs he
        refine ⟨_, ?_, .data hd hc hr⟩
        split
        · exact con_ok (hD _ _ hd) hd hc hes he hw hr
        · exact fun ρ' ha => build_ok (hw ρ' ha)
      · cases h
  | field _ hi ih =>
    refine good_of_ex ?_ (fun _ _ _ _ => rfl)
    intro n u σ jρ j τ h he
    cases n with
    | zero => simp [ex] at h
    | succ n =>
      simp only [ex, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨d, hd, h⟩ := h
      replace hd := Cfg.ty_ok hT hd
      split at h
      · rename_i c' fs' hcs
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨f, τ'⟩, hf, ⟨j', t'⟩, hs, h⟩ := h
        split at h
        · rename_i hts; cases h
          obtain ⟨w, hw, hr⟩ := ih.1 _ _ _ _ _ _ hs he
          obtain ⟨c, fs, jv, hc, hl, rfl⟩ := case_parts hd hts hr
          have hc0 := hc
          rw [hcs] at hc0
          rename_i t _ _ _ _ _ _ _
          have : (c', fs') = (c, fs) := by
            exact (List.mem_singleton.mp (List.mem_of_getElem? hc0)).symm
          cases this
          obtain ⟨v', w', a, b, c'', e⟩ := field_ok (hD _ _ hd) hd hc hl hf (hw jρ Agree.refl)
          rw [hi] at a; cases a
          refine ⟨w', ?_, c''⟩
          intro ρ' ha
          obtain ⟨_, w'', _, b', _, e'⟩ := field_ok (hD _ _ hd) hd hc hl hf (hw ρ' ha)
          rw [e] at e'; cases e'; exact b'
        · cases h
      · cases h
  | call _ hf _ _ ih1 ih2 => exact call_ok hP ih1 hf ih2
  | prim _ hrun ih =>
    refine good_of_ex ?_ (fun _ _ _ _ => rfl)
    intro n u σ jρ j τ h he
    cases n with
    | zero => simp [ex] at h
    | succ n =>
      simp only [ex, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨js, ts⟩, hs, τ', ht, h⟩ := h
      cases h
      obtain ⟨ws, hw, hr⟩ := ih _ _ _ _ _ _ hs he
      obtain ⟨w, a, b⟩ := LangOK.op_ok ht hr hrun
      exact ⟨w, fun ρ' ha => mkPrim_ok (hw ρ' ha) a, b⟩
  | case _ ha hx _ ih1 ih2 => exact case_st hT hD ih1 ha hx ih2
  | @host ρ f es k vs v _ _ hx ihf ihs =>
    refine good_of_ex ?_ (fun _ _ _ _ => rfl)
    intro n u σ jρ j τ h he
    cases n with
    | zero => simp [ex] at h
    | succ n =>
      simp only [ex, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨jf, tf⟩, h1, ⟨js, ts⟩, h2, h⟩ := h
      cases tf with
      | fn a r0 =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨r, h3, h⟩ := h
        split at h
        · rename_i hr; cases h
          obtain ⟨wf, hwf, hrf⟩ := ihf.1 _ _ _ _ _ _ h1 he
          obtain ⟨ws, hws, hrs⟩ := ihs _ _ _ _ _ _ h2 he
          cases hrf with | fn hk =>
          obtain ⟨w, hw, hrw⟩ := hh k ts _ vs ws v (by rw [hk]; exact h3) hr hrs hx
          rw [hk] at hw
          exact ⟨w, fun ρ' ha => .host (hwf ρ' ha) (hws ρ' ha) hw hrw, hrw⟩
        · cases h
      | _ => simp at h
  | nil =>
    intro n u σ jρ js ts h _
    cases n with
    | zero => simp [exs] at h
    | succ n => simp only [exs, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[], fun _ _ => .nil, .nil⟩
  | cons _ _ ih1 ih2 =>
    intro n u σ jρ js ts h he
    cases n with
    | zero => simp [exs] at h
    | succ n =>
      simp only [exs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨j, t⟩, h1, ⟨js', ts'⟩, h2, h⟩ := h
      cases h
      obtain ⟨w, a, b⟩ := ih1.1 _ _ _ _ _ _ h1 he
      obtain ⟨ws, a', b'⟩ := ih2 _ _ _ _ _ _ h2 he
      exact ⟨w :: ws, fun ρ' ha => .cons (a ρ' ha) (a' ρ' ha), .cons b b'⟩

theorem fns_ok {fuel} : ∀ {P : Prog} {JP : JProg}, fnsJS C fuel P = some JP → ProgOK C P JP := by
  intro P
  induction P with
  | nil => intro JP _ f ps b h; simp at h
  | cons q P ih =>
    obtain ⟨g, ps, e⟩ := q
    intro JP h f ps' b hf
    simp only [fnsJS, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨fn, h1, JP', h2, h⟩ := h
    cases h
    simp only [List.lookup] at hf ⊢
    split at hf
    · rename_i he; cases hf
      have : f = g := by simpa using he
      subst this; exact ⟨fn, fuel, rfl, h1⟩
    · exact ih h2 f ps' b hf

/-- **The JavaScript `toJS` gives is right**: where the core's call of `f` at `vs` gives `v`, the JavaScript
function, called with those arguments, returns that value. -/
theorem toJS_ok [Oracle] (hT : C.TypesOK) (hh : HostOK C.D) (h : toJS C P = some JP) {f ps b ts r vs ws v} (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r))
    (hr : RepL C.D ts vs ws) (hv : Ev P (ps.zip vs) b v) :
    ∃ fn w, JP.lookup f = some fn ∧ fn.params.length = ws.length ∧ Runs JP fn ws w ∧ Rep C.D r v w := by
  unfold toJS at h
  split at h
  · rename_i hD
    have hP := fns_ok h
    obtain ⟨fn, fuel, hfn, hjs⟩ := hP f ps b hf
    obtain ⟨a, _, w, c, d⟩ := runs_ok hS hfn hjs (main hT (wf_of hD) hh hP hv) hr
    exact ⟨fn, w, hfn, a, c, d⟩
  · cases h

/-- `toJS_ok`, for a program whose JavaScript need not be written down: that there is one is a computation. -/
theorem ts_ok [Oracle] (hT : C.TypesOK) (hh : HostOK C.D) (h : (toJS C P).isSome = true) {f ps b ts r vs v} (hf : P.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r))
    (hv : Ev P (ps.zip vs) b v) {ws} (hr : RepL C.D ts vs ws) :
    ∃ JP fn w, toJS C P = some JP ∧ JP.lookup f = some fn ∧ fn.params.length = ws.length ∧ Runs JP fn ws w ∧ Rep C.D r v w := by
  obtain ⟨JP, hJ⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨fn, w, a⟩ := toJS_ok hT hh hJ hf hS hr hv
  exact ⟨JP, fn, w, hJ, a⟩

end Leanto.Verification.ToJS

namespace Leanto.Verification.ToJS
open Leanto.Verification Leanto.Core

/-! ## That the whole program translates, one function at a time

The kernel can check `(toJS C P).isSome = true` by evaluating it, but for a large program that is
one evaluation of every function at once, whose cache it keeps to the end (about 8 GB for 331
functions). These split it: one small check per function (`fnOK`), and once that the types have a
shape the language can hold (`shapesOK`); `toJS_isSome_of` puts them together. -/

/-- That one function translates, as `toJS` translates it. -/
def fnOK (C : Cfg) (x : String × List String × E) : Prop :=
  (fnJS C levels x.1 x.2.1 x.2.2).isSome = true

/-- `p` of each element. -/
def allOf {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | a :: l => p a ∧ allOf p l

theorem fnsJS_isSome {C : Cfg} :
    ∀ {Q : Prog}, allOf (fnOK C) Q → (fnsJS C levels Q).isSome = true
  | [], _ => rfl
  | (f, ps, e) :: Q, ⟨h, hs⟩ => by
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨gs, hgs⟩ := Option.isSome_iff_exists.mp (fnsJS_isSome hs)
    simp only [fnsJS, hg, hgs, Option.bind_eq_bind, Option.bind_some, Option.isSome_some]

theorem toJS_isSome_of {C : Cfg} {P : Prog} (hD : C.D.all (fun (_, d) => okShape C.D d) = true)
    (hF : allOf (fnOK C) P) : (toJS C P).isSome = true := by
  unfold toJS; rw [if_pos hD]; exact fnsJS_isSome hF

/-- That the first `k` functions of `l` translate, as one value the kernel works out. -/
def okUpTo (C : Cfg) : Nat → Prog → Bool
  | 0, _ => true
  | _, [] => true
  | k + 1, (f, ps, e) :: l => (fnJS C levels f ps e).isSome && okUpTo C k l

theorem allOf_of_okUpTo {C : Cfg} :
    ∀ {k : Nat} {l : Prog}, okUpTo C k l = true → allOf (fnOK C) (l.drop k) → allOf (fnOK C) l
  | 0, _, _, h => h
  | _ + 1, [], _, _ => trivial
  | k + 1, (f, ps, e) :: l, hk, h => by
    simp only [okUpTo, Bool.and_eq_true] at hk
    exact ⟨hk.1, allOf_of_okUpTo hk.2 h⟩

end Leanto.Verification.ToJS
