import Leanto.Backend.Rust.RustDataProof
/-!
# Reading and building values

Fields, tags, the constructors of a type, and values made of others.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Read Model
attribute [local instance] rustLang

variable [JHost] {W : W} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {d : Data} {e : JE} {w : J} {v : Val}

/-! ## Fields -/

theorem mem_does (hr : Good W K M r) (hs : State W c ρ σ) {f u x} (hu : ty c (.mem e f) = some u) (h : exMem r c e f = some x) :
    Does W K M ρ σ u (.mem e f) x := by
  intro j hj; cases hj with | mem he ho =>
  rename_i o
  simp only [exMem, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, d, hd, h⟩ := h
  obtain ⟨⟨k1, fs1, hm1, hf1, hk1⟩, hall⟩ := ty_mem hs.noOpt hu ht hd
  rw [hs.data] at hd
  have F := W.fine hs.ok hd
  have get {x} (hx : r c t e = some x) := hr _ _ _ _ _ _ hs hx _ he
  -- a name that a pattern gave
  have name {y} (hy : c.named t d e f = some y) : ∃ v, Evals M σ (.path [y]) v ∧ Same W u j v := by
    simp only [Cx.named, Option.bind_eq_bind, Option.bind_eq_some_iff] at hy
    obtain ⟨⟨k0, ns⟩, hkn, ns', e', hy⟩ := hy
    dsimp only at e'; subst e'
    have hn := named_ok hs hd he hkn
    have := hk1 _ _ hkn; subst this
    obtain ⟨u', j', v', h1, h2, h3, h4⟩ := hn _ (lookup_of_mem F.ctors hm1) _ _ hy
    rw [hf1] at h1; cases h1
    simp only [part, ho] at h2; cases h2
    exact ⟨_, ev_var h3, h4⟩
  split at h
  · rename_i hk
    obtain ⟨n, k, g, u', hc⟩ := F.opt hk
    rw [hc] at hm1; simp at hm1
    split at h
    · rename_i hy; cases h; exact name hy
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨v, hv, hw⟩ := get hx
      rcases same_opt hs.ok hw hd hk with ⟨e, _⟩ | ⟨_, _, g', _, _, v', hc', e', rfl, hj⟩
      · cases e
      · cases e'; rw [hc] at hc'; simp at hc'
        obtain ⟨_, _, rfl, rfl⟩ := hc'
        rcases hm1 with ⟨_, rfl⟩ | ⟨_, rfl⟩; cases hf1
        simp only [List.lookup] at hf1 ho
        split at hf1 <;> cases hf1
        rename_i e; rw [e] at ho; cases ho
        exact ⟨v', ev_method hv evl_nil (by simp [method]), hj⟩
  · rename_i hk
    obtain ⟨n, k, u', hc⟩ := F.list hk
    rw [hc] at hm1; simp at hm1
    rcases hm1 with ⟨_, rfl⟩ | ⟨_, rfl⟩; cases hf1
    have hho : f = "head" ∧ u = u' ∨ f = "tail" ∧ u = t := by
      simp only [List.lookup] at hf1; split at hf1
      · rename_i e; cases hf1; exact .inl ⟨eq_of_beq e, rfl⟩
      · split at hf1 <;> cases hf1
        rename_i e; exact .inr ⟨eq_of_beq e, rfl⟩
    split at h
    · rename_i hf; have hf := eq_of_beq hf; subst hf
      simp at hho; subst hho
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨v, hv, hw⟩ := get hx
      rcases same_list hs.ok hw hd hk with ⟨e, _⟩ | ⟨_, _, _, _, _, _, _, hc', e', rfl, _, hj⟩
      · cases e
      · cases e'; simp [List.lookup] at ho; subst ho
        exact ⟨_, ev_method hv evl_nil (by simp [method]), hj⟩
    · rename_i hf; simp at hf
      simp [hf] at hho; obtain ⟨rfl, rfl⟩ := hho
      split at h
      · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨x, hx, rfl⟩ := h
        obtain ⟨v, hv, hw⟩ := get hx
        rcases same_list hs.ok hw hd hk with ⟨e, _⟩ | ⟨_, _, _, _, _, _, _, hc', e', rfl, hj, _⟩
        · cases e
        · cases e'; simp [List.lookup] at ho; subst ho
          rw [hc] at hc'; simp at hc'; obtain ⟨_, _, rfl⟩ := hc'
          exact ⟨_, ev_method hv evl_nil (by simp [method]), hj⟩
      · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨x, hx, rfl⟩ := h
        obtain ⟨w0, h0, ht⟩ := tails_look hs.ok hd hk e he
        obtain ⟨v, hv, hw⟩ := hr _ _ _ _ _ _ hs hx _ h0
        obtain ⟨vs, rfl, hl, hw⟩ := ht v hw
        rcases same_list hs.ok hw hd hk with ⟨e, _⟩ | ⟨_, _, _, _, a, _, _, hc', e', e'', hj, _⟩
        · cases e
        · cases e'; simp [List.lookup] at ho; subst ho
          rw [hc] at hc'; simp at hc'; obtain ⟨_, _, rfl⟩ := hc'
          refine ⟨_, ev_method hv (evl_one ev_int) ?_, hj⟩
          simp only [Val.list.injEq] at e''
          have : vs[(tails e).2]? = some a := by
            have := congrArg (·[0]?) e''; simpa using this
          simp [method, this]
  · rename_i hk
    obtain ⟨n, k, fs, hc, hfs⟩ := F.map hk
    rw [hc] at hm1; simp at hm1
    rcases hm1 with ⟨_, rfl⟩ | ⟨_, rfl⟩; cases hf1
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨v, hv, hw⟩ := get hx
    rcases same_map hs.ok hw hd hk with ⟨e, _⟩ | ⟨_, _, _, js, vs, hc', e', rfl, hj⟩
    · cases e
    · cases e'; rw [hc] at hc'; simp at hc'; obtain ⟨_, _, rfl⟩ := hc'
      have hn := (F.names k fs1 (by simp [hc])).1
      obtain ⟨j', v', h1, h2, h3⟩ := field_get (g := id) hj hn hn hf1
      rw [ho] at h1; cases h1
      have h2 : field (.data ["rt", "Node"] ((fs1.map (·.1)).zip vs)) f = some v' := h2
      refine ⟨v', ev_field (ev_method (m := "node") hv evl_nil ?_) h2, h3⟩
      simp [method]
  · rename_i hk1' hk2' hk3'
    have hp : plain d := ⟨hk1', hk2', hk3'⟩
    split at h
    · rename_i hsh
      have tg : tagged d := .inr ⟨hp, hsh⟩
      split at h
      · rename_i hy; cases h; exact name hy
      · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨x, hx, ⟨k0, ns⟩, hkn, rfl⟩ := h
        obtain ⟨v, hv, hw⟩ := get hx
        have := hk1 _ _ hkn; subst this
        have hi := known_ok hs hd tg hw he hkn
        have hl := lookup_of_mem F.ctors hm1
        have hp := (pattern_ok hs hw hd tg hl (ns := [(f, "x")]) (by simpa using ⟨_, lookup_mem hf1⟩)).1 hi
        obtain ⟨j', h1, h2⟩ := field_at hs.ok hw hd tg hl hi hf1
        simp only [part, ho] at h1; cases h1
        refine ⟨W.at v f, ev_match hv (new := binds W v [(f, "x")]) (e := .path ["x"]) (by simp [armOf, anyPat, hp]) (ev_var (by simp [binds])), h2⟩
    · rename_i hsh
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨v, hv, hw⟩ := get hx
      have hb : t ≠ boolTy := by rintro rfl; obtain ⟨_, e, _⟩ := same_boolTy hs.ok hw; cases e
      rcases same_plain hw hd hp hb with ⟨_, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, e, _⟩ | ⟨k, fs, js, vs, _, hc, hj, e, rfl⟩ | ⟨_, _, _, _, e, _⟩
      · cases e
      · cases e
      · cases e; rw [hc] at hm1; simp at hm1; obtain ⟨rfl, rfl⟩ := hm1
        obtain ⟨n1, n2, _⟩ := F.names k1 fs1 (by simp [hc])
        obtain ⟨j', v', h1, h2, h3⟩ := field_get (g := W.field) hj n1 n2 hf1
        rw [ho] at h1; cases h1
        exact ⟨v', ev_field hv (by simp only [field]; rw [← hs.w] at h2 ⊢; exact h2), h3⟩
      · exact absurd e hsh
theorem idx_does (hr : Good W K M r) (hs : State W c ρ σ) {i u x} (hu : ty c (.idx e i) = some u) (h : (do some (.field (← on r c e) (toString i))) = some x) :
    Does W K M ρ σ u (.idx e i) x := by
  intro j hj; cases hj with | idx he hi =>
  simp only [on, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, ⟨t, ht, hx⟩, rfl⟩ := h
  obtain ⟨v, hv, hw⟩ := hr _ _ _ _ _ _ hs hx _ he
  rw [ty.eq_def] at hu
  simp only [ht, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, hs.data] at hu
  obtain ⟨d, hd, hu⟩ := hu
  split at hu <;> try cases hu
  rename_i k fs hc
  simp only [Option.map_eq_some_iff, narrow_eq hs.noOpt] at hu
  obtain ⟨⟨f, _⟩, hf, rfl⟩ := hu
  cases hw with
  | arr => cases hd
  | pair hd' _ _ hc' hj =>
    rw [hd] at hd'; cases hd'; rw [hc] at hc'; cases hc'
    obtain ⟨_, v, h1, h2, h3⟩ := sameL_get hj (i := i) (by simp [hf]; rfl)
    rw [hi] at h1; cases h1
    exact ⟨v, ev_field hv (by simp only [field, to_nat, Option.bind_some]; exact h2), h3⟩

/-! ## Which constructor -/

theorem tag_does (hr : Good W K M r) (hs : State W c ρ σ) {s no x b} (h : exTag r c e s no = some x) (ht : Tests K c ρ e s b) :
    Evals M σ x (.bool (b != no)) := by
  simp only [exTag, Option.bind_eq_bind, Option.bind_eq_some_iff, hs.data] at h
  obtain ⟨t, he, d, hd, h⟩ := h
  obtain ⟨w, hw, ht⟩ := tests_ok hs ht
  split at h; · cases h
  rename_i hl
  obtain ⟨fs, hl⟩ : ∃ fs, d.ctors.lookup s = some fs := by cases h : d.ctors.lookup s; simp [h] at hl; exact ⟨_, rfl⟩
  split at h
  · rename_i hk; have hk := eq_of_beq hk
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨v, hv, hsv⟩ := hr _ _ _ _ _ _ hs hx _ hw
    obtain ⟨_, hi⟩ := ht _ _ _ hd hsv (fun t' e => by rw [he] at e; cases e; rfl)
    rw [Is, ite_eq_left hk] at hi
    have hb : b = (w.isNull == (d.ctors.head?.map (·.1) == some s)) := by
      rw [← null_iff, ← beq_iff_eq (a := d.ctors.head?.map (·.1))] at hi
      revert hi; cases b <;> cases w.isNull <;> cases (d.ctors.head?.map (·.1) == some s) <;> simp
    subst hb
    rcases same_opt hs.ok hsv hd hk with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl, _⟩ <;>
      cases (d.ctors.head?.map (·.1) == some s) <;> cases no <;> exact ev_method hv evl_nil (by simp [method, J.isNull])
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨v, hv, hsv⟩ := hr _ _ _ _ _ _ hs hx _ hw
    obtain ⟨tg, hi⟩ := ht _ _ _ hd hsv (fun t' e => by rw [he] at e; cases e; rfl)
    obtain ⟨h1, h2⟩ := pattern_ok hs hsv hd tg hl (ns := []) (by simp)
    refine orNot_ev ?_
    cases b
    · exact ev_is hv (r := none) (by simp [anyPat, h2 (fun h => absurd (hi.2 h) (by simp))])
    · exact ev_is hv (r := some (binds W v [])) (by simp [anyPat, h1 (hi.1 rfl)])

omit [JHost] in
theorem enum_does (hs : State W c ρ σ) (hd : W.data t = some d) {s x} (h : c.enum d s = some x) :
    plain d ∧ d.shape = .enum ∧ s ∈ d.ctors.map (·.1) ∧ Evals M σ x (.data (W.ctor d s) []) := by
  have F := W.fine hs.ok hd
  unfold Cx.enum at h; split at h <;> cases h
  rename_i hs'; simp only [Bool.and_eq_true, beq_iff_eq] at hs'
  obtain ⟨h1, h2⟩ := hs'
  obtain ⟨fs, hl⟩ := Option.isSome_iff_exists.1 h2
  have hp : plain d := F.shape.2 (by rw [h1]; nofun)
  have hm := lookup_mem hl
  refine ⟨hp, h1, List.mem_map_of_mem (f := (·.1)) hm, ?_⟩
  rw [ctor_eq hs]; exact ev_ctor hs (F.own hp (.inl h1) _ _ hm (F.enum hp h1 _ _ hm))
theorem str_does (hs : State W c ρ σ) {s x} (h : exStr c t s = some x) : Does W K M ρ σ t (.str s) x := by
  intro w hw; cases hw
  unfold exStr at h; split at h
  · cases h; exact ⟨_, ev_str, .str⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, hs.data] at h
    obtain ⟨d, hd, h⟩ := h
    obtain ⟨hp, h1, h2, h3⟩ := enum_does (M := M) hs hd h
    exact ⟨_, h3, .enum hd hp h1 h2⟩
omit [JHost] in
theorem ctor_inj (hW : W.ok = true) (hd : W.data t = some d) {k k'} (h : k ∈ d.ctors.map (·.1)) (h' : k' ∈ d.ctors.map (·.1)) (e : W.ctor d k = W.ctor d k') : k = k' := by
  simp only [Tree.W.ctor] at e
  have e := List.append_cancel_left e; simp only [List.cons.injEq, and_true] at e
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h'
  exact congrArg Prod.fst (one_of (g := fun p => W.variant p.1) (W.fine hW hd).variants ha hb e)
theorem is_does (hr : Good W K M r) (hs : State W c ρ σ) {s no x b} (h : exIs r c e s no = some x) (he : DEv K ρ (.eqs e s) (.bool b)) :
    Evals M σ x (.bool (b != no)) := by
  simp only [exIs, Option.bind_eq_bind, Option.bind_eq_some_iff, hs.data, Option.some.injEq] at h
  obtain ⟨t, ht, x, hx, d, hd, y, hy, rfl⟩ := h
  generalize hj : J.bool b = j at he
  cases he with | eqs he =>
  cases hj
  obtain ⟨v, hv, hw⟩ := hr _ _ _ _ _ _ hs hx _ he
  obtain ⟨hp, h1, h2, h3⟩ := enum_does (M := M) hs hd hy
  rename_i s'
  rcases same_plain hw hd hp (not_bool hs.ok hd (by rw [h1]; nofun)) with ⟨_, _, _, _, _, _, _, e, _⟩ | ⟨_, _, h4, e, rfl⟩ | ⟨_, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩
  · cases e
  · cases e
    refine ev_bin (by cases no <;> simp) hv h3 ?_
    have : decide (W.ctor d s' = W.ctor d s) = decide (s' = s) := by
      rw [decide_eq_decide]; exact ⟨ctor_inj hs.ok hd h4 h2, fun e => by rw [e]⟩
    cases no <;> simp only [binop, like, Option.bind_eq_bind, Option.bind_some, this] <;> simp [plainEq]
  · cases e
  · cases e

/-! ## Values made of others -/

omit [JHost] in
theorem all_length {r : Ty → JE → Option RE} : ∀ {ts es xs}, all r ts es = some xs → xs.length = ts.length
  | [], [], _, h => by cases h; rfl
  | t :: ts, e :: es, _, h => by
    simp only [all, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, _, xs, hxs, rfl⟩ := h
    simp [all_length hxs]
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h
theorem fields_does (hr : Good W K M r) (hs : State W c ρ σ) {ts : List (String × Ty)} {es fs ws} (h : exFields r c ts es = some fs) (he : DEvs K ρ es ws) :
    ∃ vs, EvalsL M σ (fs.map (·.2)) vs ∧ fs.map (·.1) = ts.map (W.field ·.1) ∧ SameL W (ts.map (·.2)) ws vs := by
  simp only [exFields, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨xs, hx, rfl⟩ := h
  obtain ⟨vs, h1, h2⟩ := all_does hr hs hx he
  have hl := all_length hx
  have hf : c.field = W.field := by rw [← hs.w]; rfl
  refine ⟨vs, ?_, ?_, h2⟩
  · rw [List.map_snd_zip (by simp at hl ⊢; omega)]; exact h1
  · rw [List.map_fst_zip (by simp at hl ⊢; omega), hf]
omit [JHost] in
/-- A structure, or a constructor with its fields. -/
theorem made_ev (hs : State W c ρ σ) {p} {fs : List (String × RE)} {vs} (h : EvalsL M σ (fs.map (·.2)) vs)
    (hp : fs = [] → isOwn p = true ∧ ∀ x, p = [x] → x ∈ W.reserved ∧ x ∉ ["true", "false", "None"]) :
    Evals M σ (if fs.isEmpty then .path p else .struct p fs none) (.data p ((fs.map (·.1)).zip vs)) := by
  cases fs with
  | nil => exact ev_own (hp rfl).1 (hp rfl).2 hs
  | cons => exact ev_struct h

theorem obj_does (hM : M.fns.find? (·.name == "Some") = none) (hr : Good W K M r) (hs : State W c ρ σ) {fs es x} (h : exObj r c t fs es = some x) : Does W K M ρ σ t (.obj fs es) x := by
  intro w hw; cases hw with | obj hw =>
  rename_i ws
  simp only [exObj, Option.bind_eq_bind, Option.bind_eq_some_iff, hs.data] at h
  obtain ⟨d, hd, h⟩ := h
  have F := W.fine hs.ok hd
  split at h
  · rename_i a k ts hk hc
    split at h <;> try cases h
    rename_i hf; have hf := eq_of_beq hf; subst hf
    obtain ⟨_, k', f, u, hc'⟩ := F.opt hk
    rw [hc] at hc'; simp at hc'; obtain ⟨_, _, rfl⟩ := hc'
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨xs, hx, rfl⟩ := h
    obtain ⟨vs, h1, h2⟩ := all_does hr hs hx hw
    cases h2 with | cons h2 h3 =>
    cases h3
    refine ⟨.some _, ?_, .some hd hk hc h2⟩
    have hn := (hs.reserved "Some" (by simp [Tree.W.reserved])).2
    exact ev_step (andL h1 (k := fun _ (vs, σ') => (static ["Some"] vs).map (Ctl.val · σ')) (.const (by simp [static]))) fun _ => by
      rw [call, eval.eq_def]; simp only [hn, hM, Option.isSome_none, Bool.false_eq_true, ite_false]; rfl
  · rename_i a k ts hk hc
    split at h <;> try cases h
    rename_i hf; have hf := eq_of_beq hf; subst hf
    obtain ⟨_, k', u, hc'⟩ := F.list hk
    rw [hc] at hc'; simp at hc'; obtain ⟨_, _, rfl⟩ := hc'
    refine rt_does hr hs h hw fun vs hv => ?_
    cases hv with | cons h1 hv =>
    cases hv with | cons h2 hv =>
    cases hv
    rename_i a _ b
    rcases same_list hs.ok h2 hd hk with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl, rfl, _⟩
    · exact ⟨_, by cases a <;> simp [Model.rt], .cons hd hk hc h1 h2⟩
    · exact ⟨_, by cases a <;> simp [Model.rt], .cons hd hk hc h1 h2⟩
  · rename_i a k ts hk hc
    split at h <;> try cases h
    rename_i hf; have hf := eq_of_beq hf; subst hf
    obtain ⟨_, k', fs, hc', hn⟩ := F.map hk
    rw [hc] at hc'; simp at hc'; obtain ⟨_, _, rfl⟩ := hc'
    refine rt_does hr hs h hw fun vs hv => ?_
    refine ⟨_, ?_, .node hd hk hc hn hv⟩
    have hl := hv.length
    have := congrArg List.length hn; simp only [List.length_map, List.length_cons, List.length_nil] at this hl
    have hl : vs.length = 5 := by omega
    match vs, hl with
    | [a, b, c, d, e], _ => rw [hn]; simp [Model.rt]
  · rename_i k ts hsh hc
    have hp : plain d := F.shape.2 (by rw [hsh]; nofun)
    split at h <;> try cases h
    rename_i hf; have hf := eq_of_beq hf; subst hf
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨xs, hx, rfl⟩ := h
    obtain ⟨vs, a1, a2, a3⟩ := fields_does hr hs hx hw
    refine ⟨_, made_ev hs a1 fun e => ?_, by rw [a2]; exact .struct hd hp hsh hc a3⟩
    subst e
    obtain ⟨_, _, hc', ho⟩ := F.one hp (.inr hsh)
    rw [hc] at hc'; cases hc'
    refine ⟨ho hsh (by simpa using a2.symm), fun x e => ⟨F.reserved x e, F.plainName x e⟩⟩
  · rename_i hsh _ _ _
    have hp : plain d := F.shape.2 (by rw [hsh]; nofun)
    split at h <;> try cases h
    rename_i k es
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨ts, hl, h⟩ := h
    split at h <;> try cases h
    rename_i hf; have hf := eq_of_beq hf; subst hf
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨xs, hx, rfl⟩ := h
    cases hw with | cons hk hw =>
    cases hk
    obtain ⟨vs, a1, a2, a3⟩ := fields_does hr hs hx hw
    rw [ctor_eq hs]
    refine ⟨_, made_ev hs a1 fun e => ?_, by rw [a2]; exact .union hd hp hsh hl a3⟩
    subst e
    have := pair_own (F.own hp (.inr hsh) _ _ (lookup_mem hl) (by simpa using a2.symm))
    exact ⟨this.1, fun x e => absurd e (this.2 x)⟩
  · cases h
theorem tuple_does (hr : Good W K M r) (hs : State W c ρ σ) {es x} (h : exTuple r c t es = some x) : Does W K M ρ σ t (.arr es) x := by
  intro w hw; cases hw with | arr hw =>
  simp only [exTuple, Option.bind_eq_bind, Option.bind_eq_some_iff, hs.data] at h
  obtain ⟨d, hd, h⟩ := h
  have F := W.fine hs.ok hd
  split at h <;> try cases h
  rename_i k ts hsh hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨xs, hx, rfl⟩ := h
  obtain ⟨vs, h1, h2⟩ := all_does hr hs hx hw
  exact ⟨_, ev_tuple h1, .pair hd (F.shape.2 (by rw [hsh]; nofun)) hsh hc h2⟩

end Leanto.Backend.Rust.Tree
