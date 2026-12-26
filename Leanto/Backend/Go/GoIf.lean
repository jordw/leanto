import Leanto.Backend.Go.GoSide
import Leanto.Backend.Go.GoCases
/-!
# Go's tests and `switch`

A value whose constructor a test tells gets a name, if what follows uses it. `splits_ok`: this does what the general proof asks of a language.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Check.Read Model
open Flow.Body (Left After Then)
open Flow (chosen merge merge_mem Alike chosen_cons chosen_filter chosen_merge chosen_in arms_ok Single)
attribute [local instance] goLang

variable [JHost] {W : W} {K : Calls} {M : Module} {cx c c0 c' : Cx} {ρ : JEnv} {σ σ0 σ1 : Model.Env} {y n : String} {t kt : Ty} {d : Data} {e q : JE} {w : J} {v : Val} {r : Rec}
  {b yes no : To} {ss s bs : List S} {tt : Bool} {Q P : Flow.Body.Ctl Val → Prop}

/-- What is asked of what writes the expressions. -/
structure Writes (W : Tree.W) (K : Calls) (M : Module) (r : Rec) : Prop where
  good : Good W K M r
  quiet : ∀ c t e, Quiet (r c false t e)

/-! ## Names for values whose constructor is known -/

omit [JHost] in
theorem Does.at {b : To} (D : Body.Does (goSide W M cx) c0 ρ σ0 b Q) {c1 b1 σ1} (h : b c1 = some b1) (hA : Body.At (goSide W M cx) [] c0 ρ σ0 c1 ρ σ1 []) (hv : c1.vars = c0.vars) : BRuns M σ1 b1 Q :=
  D c1 b1 σ1 [] h hA hv rfl
theorem Does.from {b : To} (D : Body.Does (goSide W M cx) c0 ρ σ0 b Q) (hA : Body.At (goSide W M cx) [] c0 ρ σ0 c ρ σ []) (hv : c.vars = c0.vars) : Body.Does (goSide W M cx) c ρ σ b Q := by
  intro c1 b1 σ1 γ1 h h1 hv1 hf
  exact D c1 b1 σ1 γ1 h (hA.into h1) (hv1.trans hv) hf

theorem settle_ok (hW : W.ok = true ∧ cx.w = W) (hr : Writes W K M r) (hw : Cx.w c = W) (D : Body.Does (goSide W M cx) c0 ρ σ0 b Q) :
    ∀ {es c' seen ss σ}, settle r c b c' seen es = some ss → (∀ e ∈ es, ∃ w, DEv K ρ e w) → Body.At (goSide W M cx) [] c0 ρ σ0 c' ρ σ [] → c'.vars = c0.vars → BRuns M σ ss Q
  | [], c', seen, ss, σ, h, _, hA, hv => by unfold settle at h; exact Does.at D h hA hv
  | e :: es, c', seen, ss, σ, h, he, hA, hv => by
    have ih := fun {c' seen ss σ} (h : settle r c b c' seen es = some ss) => settle_ok hW hr hw D (σ := σ) h fun e h => he e (.tail _ h)
    unfold settle at h
    split at h
    · rename_i p t hp ht
      split at h
      · rename_i d hd
        rw [data_w hw] at hd
        split at h; · exact ih h hA hv
        rename_i hg; simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hg
        obtain ⟨⟨_, hu⟩, _⟩ := hg
        split at h; · exact ih h hA hv
        rename_i k n hk
        obtain ⟨x, h2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ss', h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨h1, hput⟩ := keeps_eq h1
        obtain ⟨w, hw'⟩ := he e (.head _)
        have hs := side_state hW hA.state
        have hy : c'.other c'.taken (c.hint e) ∉ c'.taken := fun h => hs.free _ _ (.tail _ h)
        generalize c'.other c'.taken (c.hint e) = y at *
        have hy' : y ≠ "_" := by rintro rfl; exact hy (hs.reserved _ (lits (by simp)))
        obtain ⟨v, hx, hsv⟩ := bare_ok hr.good hr.quiet h2 hs hw'
        have hi := known_ok hs hd (.inr ⟨plain_of hW.1 hd (by rw [hu]; nofun), hu⟩) hsv hw' hk
        have b1 := ih h1 (at_fact hW hA hy hw' hp hsv hd hi) hv
        split at h
        · cases h
          refine .cons (run_decl (ev_cast hx ?_) hsv.held hy') b1
          rw [show c.ctor d k = W.ctor d k by rw [← hw]; rfl]; exact is_ctor hW.1 hsv hd hu hi
        · rename_i hno; cases h
          exact b1.unused (by simpa using hno) hput
      · exact ih h hA hv
    · exact ih h hA hv
/-- The statements where some tests came out as said. -/
theorem assuming_ok (hW : W.ok = true ∧ cx.w = W) (hr : Writes W K M r) (D : Body.Does (goSide W M cx) c0 ρ σ0 b Q) {qs} (h : assuming r c qs b = some ss) (hA : Body.At (goSide W M cx) [] c0 ρ σ0 c ρ σ [])
    (hv : c.vars = c0.vars) (hq : ∀ p ∈ qs, DEv K ρ p.2 (.bool p.1)) : BRuns M σ ss Q := by
  obtain ⟨h1, e⟩ := hA.ghost.learns (side_kinds hW hA.state) (side_data hW hA.state) hq
  refine settle_ok hW hr hA.state.w D h (fun e he => ?_) (hA.into h1) (e.trans hv)
  obtain ⟨p, hp, he⟩ := List.mem_flatMap.1 he
  obtain ⟨a, b⟩ := says_ok (c := c) (hq p hp)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  have hk := (side_state hW hA.state).kinds
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨w, h, _⟩ := hk.tests (a p hp); exact ⟨w, h⟩
  · obtain ⟨w, h, _⟩ := hk.tests (b p hp); exact ⟨w, h⟩

/-! ## `if` -/

/-- `if q { a } else { b }` does what the branch that `q` chooses does. -/
theorem test_ok (hW : W.ok = true ∧ cx.w = W) (hr : Writes W K M r) (hg : Body.Ghost (goSide W M cx) c ρ σ []) {ns} (h : test r c q yes bs = some (ns, s)) (hq : DEv K ρ q (.bool tt))
    (ha : tt = true → Body.Does (goSide W M cx) c ρ σ yes Q) (hb : tt = false → ∀ σ1, Body.At (goSide W M cx) [] c ρ σ (Body.uses ns c) ρ σ1 [] → BRuns M σ1 bs Q) : BRuns M σ s Q := by
  have hs := side_state hW hg.state
  have plain : testPlain r c q yes bs = some (ns, s) → BRuns M σ s Q := by
    intro h
    obtain ⟨⟨p, x⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a', h3, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨hn, new, v, g, hx, _, hsv⟩ := before_good (cx := cx) hW hr.good _ _ _ _ _ _ hg.state h1 _ hq
    obtain ⟨_, e, rfl⟩ := same_boolTy hW.1 hsv
    cases e
    have hA := (Body.At.start (S := []) hg).grow (new := new) (fun y hy => hn y (by
      have := gives_names g; rw [List.map_append] at this; show y ∈ news p; rw [← List.append_cancel_right this]; exact hy)) (news p)
    refine .after g ?_
    cases tt with
    | true => exact .inside ⟨[], rfl⟩ (fun _ => run_if (tt := true) hx) (assuming_ok hW hr (ha rfl) h3 hA rfl (by simpa using hq))
    | false => exact .inside ⟨[], rfl⟩ (fun _ => run_if (tt := false) hx) (hb rfl _ hA)
  unfold test at h
  split at h
  · rename_i e n
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨d, hD, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    split at h; · exact plain h
    split at h; · cases h
    rename_i hn
    obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a', ha', h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ha', hput⟩ := keeps_eq ha'
    cases h
    rw [hs.data] at hD
    have hy : c.other c.taken (c.hint e) ∉ c.taken := fun h => hs.free _ _ (.tail _ h)
    generalize c.other c.taken (c.hint e) = y at *
    generalize hj : J.bool tt = j at hq
    cases hq with | eqs hv => cases hv with | mem he ho =>
    cases hj
    obtain ⟨v, hx', hsv⟩ := bare_ok hr.good hr.quiet h1 hs he
    obtain ⟨hpl, hu⟩ := tag_tagged hW.1 hsv hD rfl ho
    obtain ⟨k', fs, js, vs, h2, _, e', rfl, hi⟩ := is_union hW.1 hsv hD hpl hu
    cases e'; simp [List.lookup] at ho; subst ho
    have hk : n ∈ d.ctors.map (·.1) := by
      obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 (by rw [Option.isNone_iff_eq_none] at hn; exact hn); exact List.mem_map_of_mem (f := (·.1)) (lookup_mem hf)
    have hk' := List.mem_map_of_mem (f := (·.1)) (lookup_mem h2)
    have his : isOf (Val.data (W.ctor d k') ((fs.map (W.field ·.1)).zip vs)) [c.ctor d n] = some (decide (k' = n)) := by
      rw [hs.ctor]
      simp only [isOf, List.contains_cons, List.contains_nil, Bool.or_false, Option.some.injEq]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun e => ctor_inj hW.1 hD hk' hk e, fun e => by rw [e]⟩
    have start := Body.At.start (S := []) hg
    refine .block ?_
    by_cases hkn : k' = n
    · subst hkn
      simp only [decide_true] at ha his
      have b1 := Does.at (ha trivial) ha' (at_fact (n := k') hW start hy he hp hsv hD ((hi _).2 rfl)) rfl
      split
      · exact .inside ⟨[y], rfl⟩ (fun _ => run_is (is := true) hx' his) b1
      · rename_i hno
        exact .inside ⟨[], rfl⟩ (fun _ => run_if (tt := true) (ev_is hx' his)) (b1.unused (by simpa using hno) hput)
    · simp only [hkn, decide_false] at hb his
      split
      · exact .inside ⟨[y], rfl⟩ (fun _ => run_is (is := false) hx' his) (hb trivial _ (at_one start hy []))
      · exact .inside ⟨[], rfl⟩ (fun _ => run_if (tt := false) (ev_is hx' his)) (hb trivial _ (start.uses []))
  · exact plain h
/-- `if q { a }`, which leaves, and then `b`. -/
theorem test_then (hW : W.ok = true ∧ cx.w = W) (hr : Writes W K M r) (hg : Body.Ghost (goSide W M cx) c ρ σ []) (hE : ∃ E, σ.map (·.1) = E ++ σ0.map (·.1)) {ns} (h : test r c q yes [] = some (ns, s)) (hq : DEv K ρ q (.bool tt))
    (ha : tt = true → Body.Does (goSide W M cx) c ρ σ yes fun r => (∀ v σ1, r ≠ .val v σ1) ∧ After σ0 Q r)
    (hb : tt = false → ∀ σ1, Body.At (goSide W M cx) [] c ρ σ (Body.uses ns c) ρ σ1 [] → BRuns M σ1 bs Q) : BRuns M σ (s ++ bs) Q := by
  refine (test_ok (Q := fun r => match r with | .val _ σ1 => tt = false ∧ Body.At (goSide W M cx) [] c ρ σ (Body.uses ns c) ρ σ1 [] | r => After σ0 Q r) hW hr hg h hq
    (fun e => fun c1 b1 σ1 γ1 h1 h2 h3 h4 => (ha e c1 b1 σ1 γ1 h1 h2 h3 h4).mono fun r h => ?_) fun e σ1 h1 => .nil ⟨e, h1⟩).then (fun σ1 σ2 _ l ⟨e, h⟩ => hb e σ1 (at_left hg h l ns)) (fun _ q => q) fun σ1 σ2 e l q => q _ (left_ext hE e l).2
  cases r with
  | val v σ1 => exact absurd rfl (h.1 v σ1)
  | ret | cont => exact h.2

/-! ## `switch` -/

/-- `σ2` has what the case of a `switch` may use. -/
abbrev Here (W : Tree.W) (M : Module) (cx c0 c : Cx) (ρ : JEnv) (σ0 σ2 : Model.Env) : Prop := Body.At (goSide W M cx) [] c0 ρ σ0 c ρ σ2 []
/-- A case does what `P` says, if `y` is `v`; and without `y`, if it doesn't use it. -/
def Served (H : Model.Env → Prop) (M : Module) (y : String) (v : Val) (P : Flow.Body.Ctl Val → Prop) (p : List S × Bool) : Prop :=
  (∀ σ, H σ → BRuns M ((y, v) :: σ) p.1 P) ∧ (p.2 = false → ∀ σ, H σ → BRuns M σ p.1 P)
omit [JHost] in
theorem served_alike {H : Model.Env → Prop} {a b : List S × Bool} (h : Alike alike a b) : Served H M y v P a ↔ Served H M y v P b := by
  rcases h with rfl | h
  · exact Iff.rfl
  · simp only [alike, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨ha, hb⟩, h2⟩ := h
    have h3 : ∀ n σ, stmts n M σ a.1 = stmts n M σ b.1 := fun n => (same_runs n).1 _ _ h2
    simp only [Served, BRuns, h3, ha, hb]
theorem arm_ok (hW : W.ok = true ∧ cx.w = W) (D : Body.Does (goSide W M cx) c0 ρ σ0 b P) (hv0 : c.vars = c0.vars) (he : DEv K ρ e w) (hv : Same W kt w v) (hd : W.data kt = some d) {tagged : Bool} (hi : tagged = true → Is d n w)
    {a : Arm} (h : swArm c e kt y tagged (n, b) = some a) (hy : y ∉ c.taken) : Served (Here W M cx c0 c ρ σ0) M y v P a.2 := by
  unfold swArm at h; split at h
  · rename_i ht
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ss, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h1, hput⟩ := keeps_eq h1
    cases h
    have key : ∀ σ, Here W M cx c0 c ρ σ0 σ → BRuns M ((y, v) :: σ) ss P := fun σ hA => Does.at D h1 (at_fact hW hA hy he hq hv hd (hi ht)) hv0
    exact ⟨key, fun hu σ hA => (key σ hA).unused hu hput⟩
  · obtain ⟨ss, h1, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨fun σ hA => Does.at D h1 (at_one hA hy []) hv0, fun _ σ hA => Does.at D h1 hA hv0⟩

theorem swBody_ok (hW : W.ok = true ∧ cx.w = W) (hr : Writes W K M r) {out : String → Bool} {k : JE} {x : X} {tagged : Bool} {cs : List (String × To)} {more : List S} (h : swBody r out c k e tagged kt d x cs no more = some ss)
    (hA : Here W M cx c0 c ρ σ0 σ) (hv0 : c.vars = c0.vars) (hnd : (cs.map (·.1)).Nodup) (hO : ∀ n, out n = true → more = [])
    (hxv : Evals M σ x v) (hsv : Same W kt w v) (hv : ∃ fl, v = .data (W.ctor d n) fl) (he : DEv K ρ e w) (hd : W.data kt = some d) (hn : n ∈ d.ctors.map (·.1))
    (hi : tagged = true → Is d n w) (hk : DEv K ρ k (.str n))
    (D : out n = false → Body.Does (goSide W M cx) c0 ρ σ0 ((cs.lookup n).getD no) (After σ0 (Then (more = []) .unset (BRuns M · more Q) Q)))
    (D' : out n = true → Body.Does (goSide W M cx) c0 ρ σ0 ((cs.lookup n).getD no) fun r => (∀ v σ1, r ≠ .val v σ1) ∧ After σ0 Q r) : BRuns M σ ss Q := by
  have hs := side_state hW hA.state
  have hE : ∃ E, σ.map (·.1) = E ++ σ0.map (·.1) := hA.since.ext'.imp fun _ h => h.1
  -- in any case
  have D0 : Body.Does (goSide W M cx) c0 ρ σ0 ((cs.lookup n).getD no) (After σ0 (Then (more = []) .unset (BRuns M · more Q) Q)) := by
    cases ho : out n with
    | false => exact D ho
    | true =>
      exact fun c1 b1 σ1 γ1 h1 h2 h3 h4 => (D' ho c1 b1 σ1 γ1 h1 h2 h3 h4).mono fun r h => by
        cases r with
        | val v σ1 => exact absurd rfl (h.1 v σ1)
        | ret | cont => exact h.2
  generalize hP : After σ0 (Then (more = []) Val.unset (BRuns M · more Q) Q) = P at D D0
  have after : ∀ {a}, BRuns M σ a P → BRuns M σ (a ++ more) Q := fun h => app_ok hE (hP ▸ h)
  unfold swBody at h; dsimp only at h
  have hy : c.other c.taken (c.hint e) ∉ c.taken := fun h => hs.free _ _ (.tail _ h)
  generalize c.other c.taken (c.hint e) = y at *
  have hy' : y ≠ "_" := by rintro rfl; exact hy (hs.reserved _ (lits (by simp)))
  obtain ⟨dl, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨arms, h2, h⟩ := Option.bind_eq_some_iff.1 h
  split at h; · cases h
  rename_i hct; simp only [List.any_eq_true, not_exists, not_and, Option.isNone_iff_eq_none] at hct
  -- what is done for `n`
  obtain ⟨a1, a2, a3⟩ := arms_ok (n := n) (d := (dl, false)) (fun p a h => swArm_name h) h2
  have names1 : ∀ a ∈ arms, ∃ k ∈ cs.map (·.1), a.1 = [k] := by
    intro a ha
    have : a.1 ∈ cs.map fun p : String × To => [p.1] := a1 ▸ List.mem_map_of_mem (f := fun a : Arm => a.1) ha
    obtain ⟨p, hp, e⟩ := List.mem_map.1 this
    exact ⟨p.1, List.mem_map_of_mem (f := (·.1)) hp, e.symm⟩
  have single : Single arms := .of hnd a1
  have hdl : cs.lookup n = none → ∀ σ, Here W M cx c0 c ρ σ0 σ → BRuns M σ dl P := by
    intro hno σ hA
    rw [hno] at D0
    have hq : ∀ p ∈ cs.map (fun p => (false, JE.eqs k p.1)), DEv K ρ p.2 (.bool p.1) := fun p hp => by
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
      have : n ≠ q.1 := by rintro rfl; rw [List.lookup_eq_none_iff] at hno; simpa using hno q hq'
      have := DEv.eqs (s := q.1) hk; rwa [decide_eq_false ‹_›] at this
    split at h1
    · exact assuming_ok hW hr D0 h1 (hA.uses [y]) hv0 hq
    · exact assuming_ok hW hr D0 h1 hA hv0 hq
  have serve : Served (Here W M cx c0 c ρ σ0) M y v P (chosen n (dl, false) arms) := by
    cases hc : cs.lookup n with
    | none => rw [a3 hc]; exact ⟨fun σ hA => hdl hc _ (at_one hA hy []), fun _ => hdl hc⟩
    | some b =>
      obtain ⟨a, h4, h5⟩ := a2 b hc
      rw [hc] at D0
      rw [h5]; exact arm_ok hW D0 hv0 he hsv hd hi h4 hy
  replace serve := (served_alike (chosen_filter (n := n) single)).1 serve
  have sub := List.filter_sublist (p := fun a : Arm => !alike a.2 (dl, false)) (l := arms)
  generalize arms.filter (fun a => !alike a.2 (dl, false)) = arms' at *
  have single' : Single arms' := ⟨single.1.sublist (sub.map (·.1)), fun a h => single.2 a (sub.subset h)⟩
  -- several cases
  have several : ∀ {ss}, ss = S.switch x ((merge alike arms').map fun (ns, ss, _) => (ns.map fun n => .id (c.ctor d n), none, if arms'.any (·.2.2) then .decl y "" (some x) :: ss else ss))
        (some (if arms'.any (·.2.2) then .decl y "" (some x) :: dl else dl)) :: more → BRuns M σ ss Q := by
    rintro _ rfl
    have hm := chosen_merge (same := alike) (n := n) (d := (dl, false)) single'
    replace serve := (served_alike hm).2 serve
    have mem : ∀ g ∈ merge alike arms', ∀ k ∈ g.1, k ∈ d.ctors.map (·.1) := by
      intro g hg k hk
      rcases merge_mem g hg k hk with ⟨_, h, _⟩ | ⟨a, ha, h⟩
      · cases h
      · obtain ⟨k', h5, h6⟩ := names1 a (sub.subset ha)
        rw [h6] at h; simp at h; subst h
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h5
        obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 (hct p hp)
        exact List.mem_map_of_mem (f := (·.1)) (lookup_mem hf)
    obtain ⟨fl, rfl⟩ := hv
    have cc := case_chosen (body := fun ss => if arms'.any (·.2.2) = true then S.decl y "" (some x) :: ss else ss) (dl := dl) (fl := fl) hW.1 hd hn (C := c.ctor d) (fun k => hs.ctor d k) mem
    refine after (a := [_]) (.inside ⟨[], rfl⟩ (fun _ => run_switch hxv cc) ?_)
    split
    · exact .cons (run_decl hxv hsv.held hy') (serve.1 σ hA)
    · rename_i hno
      refine serve.2 ?_ σ hA
      have none : ∀ a ∈ arms', a.2.2 = false := by simpa using hno
      have e : (chosen n (dl, false) (merge alike arms')).2 = (chosen n (dl, false) arms').2 := by
        rcases hm with e | e; exact congrArg (·.2) e
        simp only [alike, Bool.and_eq_true, Bool.not_eq_true'] at e; exact e.1.1.trans e.1.2.symm
      rw [e]; rcases chosen_in (n := n) (d := ((dl, false) : List S × Bool)) (as := arms') with e | ⟨a, ha, e⟩ <;> rw [e]; exact none a ha
  generalize hfs : cs.filter (fun (n, _) => arms'.any (·.1 == [n])) = fs at h
  cases arms' with
  | nil =>
    cases h
    exact sequence_ok hE (hP ▸ serve.2 rfl σ hA)
  | cons a as =>
    cases as with
    | cons a' as => exact several (Option.some.inj h).symm
    | nil =>
      cases fs with
      | nil => exact several (Option.some.inj h).symm
      | cons p fs =>
        -- the only case
        obtain ⟨m, b⟩ := p
        have hm : (m, b) ∈ cs.filter (fun (n, _) => [a].any (·.1 == [n])) := hfs ▸ .head _
        obtain ⟨hm, ha⟩ := List.mem_filter.1 hm
        have ha : a.1 = [m] := by simpa using ha
        have hq := DEv.eqs (s := m) hk
        have other : n ≠ m → ∀ {ns} σ2, Body.At (goSide W M cx) [] c ρ σ (Body.uses ns c) ρ σ2 [] → BRuns M σ2 dl P := fun hne ns σ2 h => by
          rw [chosen_cons, ha, ite_eq_right (by simpa using hne)] at serve; exact serve.2 rfl σ2 (at_same hA h)
        have this : n = m → (cs.lookup n).getD no = b := by rintro rfl; rw [lookup_of_mem hnd hm]; rfl
        dsimp only at h
        split at h
        · rename_i ho
          obtain ⟨⟨ns, s⟩, h4, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain rfl := hO m ho
          refine test_then hW hr hA.ghost hE h4 hq (fun e => ?_) fun e σ2 h => ?_
          · obtain rfl := of_decide_eq_true e
            exact Does.from (this rfl ▸ D' ho) hA hv0
          · have hE2 : ∃ E, σ2.map (·.1) = E ++ σ0.map (·.1) := (at_same hA h).since.ext'.imp fun _ h => h.1
            have := app_ok (b := []) hE2 (hP ▸ other (of_decide_eq_false e) σ2 h); rwa [List.append_nil] at this
        · obtain ⟨⟨ns, s⟩, h4, rfl⟩ := Option.map_eq_some_iff.1 h
          refine after (test_ok hW hr hA.ghost h4 hq (fun e => ?_) fun e σ2 h => other (of_decide_eq_false e) σ2 h)
          obtain rfl := of_decide_eq_true e
          exact Does.from (this rfl ▸ D0) hA hv0

/-- **Go's tests and `switch` do what the general proof asks.** -/
theorem splits_ok (hW : W.ok = true ∧ cx.w = W) (hr : Writes W K M r) : Body.SplitsOk (goSide W M cx) K (fun _ => True) (splits r) where
  branch_normal _ _ := trivial
  guard_normal _ _ := trivial
  cases_normal _ _ _ := trivial
  branch {_ c q yes no rest b ρ σ γ tt Q} _ h _ _ _ hg hf hq hD := by
    obtain rfl : γ = [] := List.map_eq_nil_iff.1 hf
    obtain ⟨b', h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ns, s⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bm, h3, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have D := hD _ _ h3 rfl
    refine app_ok (σ := σ) ⟨[], rfl⟩ (test_ok hW hr hg h2 hq (fun e => ?_) fun e σ1 h => ?_)
    · subst e; exact D
    · subst e; exact assuming_ok hW hr D h1 (at_same (Body.At.start hg) h) rfl (by simpa using hq)
  guard {_ c q yes no b ρ σ γ tt Q} _ h _ _ hg hf hq h1 h2 := by
    obtain rfl : γ = [] := List.map_eq_nil_iff.1 hf
    obtain ⟨⟨ns, s⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b', h4, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine test_then hW hr hg ⟨[], rfl⟩ h3 hq h1 fun e σ1 h => ?_
    subst e; exact assuming_ok hW hr (h2 rfl) h4 h rfl (by simpa using hq)
  cases {out _ c la k cs no rest b ρ σ γ n Q} _ h hnd _ hO _ _ hg hf hk hD hD' := by
    obtain rfl : γ = [] := List.map_eq_nil_iff.1 hf
    have on : ∀ {e : JE} {tagged : Bool}, swOn r out c k e tagged cs no rest = some b →
        (∃ w, DEv K ρ e w ∧ ∀ v t d, Same W t w v → W.data t = some d → (∃ fl, v = .data (W.ctor d n) fl) ∧ n ∈ d.ctors.map (·.1) ∧ (tagged = true → Is d n w)) → BRuns M σ b Q := by
      rintro e tagged h ⟨w, he, hw⟩
      obtain ⟨kt, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
      rw [(side_state hW hg.state).data] at hd
      obtain ⟨⟨p, x⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨more, h3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ss, h2, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      obtain ⟨hn, new, v, g, hx, _, hsv⟩ := before_good (cx := cx) hW hr.good _ _ _ _ _ _ hg.state h1 _ he
      obtain ⟨hv, hm, hi⟩ := hw v kt d hsv hd
      have hA := (Body.At.start (S := []) hg).grow (new := new) (fun y hy => hn y (by
        have := gives_names g; rw [List.map_append] at this; show y ∈ news p; rw [← List.append_cancel_right this]; exact hy)) (news p)
      exact .after g (swBody_ok hW hr h2 hA rfl hnd (fun n ho => hO n ho _ _ h3) hx hsv hv he hd hm hi hk (fun ho => hD ho _ _ h3 rfl) hD')
    unfold splits at h; dsimp only at h; split at h
    · refine on h ?_
      generalize hj : J.str n = j at hk
      cases hk with | mem he ho =>
      subst hj
      refine ⟨_, he, fun v t d hsv hd => ?_⟩
      obtain ⟨hpl, hu⟩ := tag_tagged hW.1 hsv hd rfl ho
      obtain ⟨k', fs, js, vs, h2, _, e', rfl, hi⟩ := is_union hW.1 hsv hd hpl hu
      cases e'; simp [List.lookup] at ho; subst ho
      exact ⟨⟨_, rfl⟩, List.mem_map_of_mem (f := (·.1)) (lookup_mem h2), fun _ => (hi _).2 rfl⟩
    · refine on h ⟨_, hk, fun v t d hsv hd => ⟨?_, ?_, nofun⟩⟩
      · generalize hj : J.str n = j at hsv
        cases hsv with
        | str => cases hd
        | enum hd' => rw [hd] at hd'; cases hd'; cases hj; exact ⟨_, rfl⟩
        | _ => cases hj
      · generalize hj : J.str n = j at hsv
        cases hsv with
        | str => cases hd
        | enum hd' _ _ h => rw [hd] at hd'; cases hd'; cases hj; exact h
        | _ => cases hj

/-- **What `write` writes for statements does what they do.** -/
theorem write_ok (hW : W.ok = true ∧ cx.w = W) (hr : ∀ n, Writes W K M (ex n)) (T : Ty) (n : Nat) : Body.GoOk (goSide W M cx) K T (write T n) :=
  Body.sts_ok (fun n => before_good hW (hr n).good) (Body.branches_ok (fun n => splits_ok hW (hr n)) (fun _ => trivial) fun _ _ _ => Body.nothing_ok) n

end Leanto.Backend.Go.Tree
