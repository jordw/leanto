import Leanto.Backend.Rust.RustTreeProof
/-!
# Expressions of types that hold fields

Building a value, reading its fields, and asking which constructor made it.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Read Model
attribute [local instance] rustLang

variable [JHost] {W : W} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {d : Data} {e : JE} {w : J} {v : Val}

/-! ## Several expressions -/

theorem all_does (hr : Good W K M r) (hs : State W c ρ σ) : ∀ {ts es xs ws}, all (r c) ts es = some xs → DEvs K ρ es ws →
    ∃ vs, EvalsL M σ xs vs ∧ SameL W ts ws vs
  | [], [], _, _, h, he => by cases h; cases he; exact ⟨[], evl_nil, .nil⟩
  | t :: ts, e :: es, _, _, h, he => by
    simp only [all, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, xs, hxs, rfl⟩ := h
    cases he with | cons h1 h2 =>
    obtain ⟨v, hv, hw⟩ := hr _ _ _ _ _ _ hs hx _ h1
    obtain ⟨vs, hvs, hws⟩ := all_does hr hs hxs h2
    exact ⟨v :: vs, evl_cons hv hvs, .cons hw hws⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by cases h
theorem rt_does (hr : Good W K M r) (hs : State W c ρ σ) {f ts es x ws} (h : (do some (rt f (← all (r c) ts es))) = some x) (he : DEvs K ρ es ws)
    (hv : ∀ vs, SameL W ts ws vs → ∃ v, Model.rt f vs = some v ∧ Same W t w v) : ∃ v, Evals M σ x v ∧ Same W t w v := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨xs, hx, rfl⟩ := h
  obtain ⟨vs, h1, h2⟩ := all_does hr hs hx he
  obtain ⟨v, h3, h4⟩ := hv vs h2
  refine ⟨v, ev_static h1 ?_, h4⟩
  match vs with
  | [] | _ :: _ :: _ => simpa [static] using h3
  | [v'] =>
    simp only [static]; by_cases e1 : f = "from"
    · subst e1; unfold Model.rt at h3; revert h3; split <;> simp
    · by_cases e2 : f = "lit"
      · subst e2; unfold Model.rt at h3; revert h3; split <;> simp
      · simpa [e1, e2] using h3

/-! ## Names of constructors -/

theorem ev_own {p : List String} (h : isOwn p = true) (hl : ∀ x, p = [x] → x ∈ W.reserved ∧ x ∉ ["true", "false", "None"]) (hs : State W c ρ σ) :
    Evals M σ (.path p) (.data p []) := by
  match p, h with
  | [x], _ =>
    have ⟨h1, h2⟩ := hl x rfl
    simp at h2
    exact ev_name (hs.reserved _ h1).2 (by simp [global, h2])
  | [t, k], h =>
    simp [isOwn] at h
    refine ev_global ?_
    simp only [global]
    split
    · rename_i e; rcases h with h | h; exact absurd e.1 h; exact absurd e.2 h.1
    · split
      · rename_i e; rcases h with h | h; exact absurd e.1 h; exact absurd e.2 h.2
      · rfl
theorem pair_own {p : List String} (h : isPair p = true) : isOwn p = true ∧ ∀ x, p ≠ [x] := by
  simp only [isPair, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩; rintro x rfl; simp at h
theorem ev_ctor (hs : State W c ρ σ) {d k} (h : isPair (W.ctor d k) = true) : Evals M σ (.path (W.ctor d k)) (.data (W.ctor d k) []) :=
  ev_own (pair_own h).1 (fun _ e => absurd e ((pair_own h).2 _)) hs
theorem ctor_eq (hs : State W c ρ σ) (d k) : c.ctor d k = W.ctor d k := by rw [← hs.w]; rfl

/-! ## The empty value, and which test says that a value is it -/

theorem empty_does (hs : State W c ρ σ) {x} (h : exEmpty c t = some x) : Does W K M ρ σ t .null x := by
  intro w hw; cases hw
  simp only [exEmpty, Option.bind_eq_bind, Option.bind_eq_some_iff, hs.data] at h
  obtain ⟨d, hd, h⟩ := h
  split at h <;> cases h
  · rename_i hk; exact ⟨.list [], ev_static evl_nil (by simp [static]), .nil hd hk⟩
  · rename_i hk; exact ⟨.leaf, ev_static evl_nil (by simp [static]), .leaf hd hk⟩
  · rename_i hk; exact ⟨.none, ev_name (hs.reserved _ (by simp [Tree.W.reserved])).2 (by simp [global]), .none hd hk⟩

omit [JHost] in
theorem list_same (hW : W.ok = true) (hd : W.data t = some d) (hk : d.kind = .list) (v0) (h : Same W t w v0) :
    ∃ vs, v0 = .list vs ∧ 0 ≤ vs.length ∧ Same W t w (.list (vs.drop 0)) := by
  rcases same_list hW h hd hk with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl, rfl, _⟩ <;> exact ⟨_, rfl, Nat.zero_le _, h⟩
/-- What `e` is a tail of. -/
theorem tails_look (hW : W.ok = true) (hd : W.data t = some d) (hk : d.kind = .list) : ∀ (e : JE) {w}, DEv K ρ e w →
    ∃ w0, DEv K ρ (tails e).1 w0 ∧ ∀ v0, Same W t w0 v0 → ∃ vs, v0 = .list vs ∧ (tails e).2 ≤ vs.length ∧ Same W t w (.list (vs.drop (tails e).2))
  | .mem e f, w, h => by
    by_cases hf : f = "tail"
    · subst hf
      cases h with | mem h ho =>
      obtain ⟨w0, h0, ih⟩ := tails_look hW hd hk e h
      refine ⟨w0, h0, fun v0 hv => ?_⟩
      obtain ⟨vs, rfl, hl, hs⟩ := ih v0 hv
      rcases same_list hW hs hd hk with ⟨e, _⟩ | ⟨_, _, _, _, _, _, _, _, e, e', _, hs'⟩
      · cases e
      · cases e; simp [List.lookup] at ho; subst ho
        simp only [Val.list.injEq] at e'
        refine ⟨vs, rfl, ?_, ?_⟩
        · have := congrArg List.length e'; simp at this; simp only [tails]; omega
        · simp only [tails]; rw [← List.tail_drop, e']; exact hs'
    · have : tails (.mem e f) = (.mem e f, 0) := by unfold tails; split; rename_i e'; cases e'; exact absurd rfl hf; rfl
      rw [this]; exact ⟨w, h, list_same hW hd hk⟩
  | .var _, w, h | .big .., w, h | .num .., w, h | .str _, w, h | .bool _, w, h | .null, w, h | .obj .., w, h | .arr _, w, h | .spread .., w, h
  | .idx .., w, h | .cond .., w, h | .call .., w, h | .prim .., w, h | .host .., w, h | .isNull _, w, h | .ncmp .., w, h | .eqs .., w, h | .not _, w, h
  | .and .., w, h | .or .., w, h => ⟨w, h, list_same hW hd hk⟩

/-- `x`, or its opposite. -/
theorem orNot_ev {no x b} (h : Evals M σ x (.bool b)) : Evals M σ (orNot no x) (.bool (b != no)) := by
  cases no
  · simpa [orNot] using h
  · simpa [orNot] using ev_un h (o := "!") (w := .bool !b) (by simp [unop])
theorem null_does (hr : Good W K M r) (hs : State W c ρ σ) {no x} (h : exNull r c e no = some x) (he : DEv K ρ e w) :
    Evals M σ x (.bool (w.isNull != no)) := by
  simp only [exNull, Option.bind_eq_bind, Option.bind_eq_some_iff, hs.data] at h
  obtain ⟨t, ht, d, hd, h⟩ := h
  split at h
  · rename_i hk
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨v, hv, hw⟩ := hr _ _ _ _ _ _ hs hx _ he
    rcases same_opt hs.ok hw hd hk with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl, _⟩ <;>
      cases no <;> exact ev_method hv evl_nil (by simp [method, J.isNull])
  · rename_i hk
    obtain ⟨w0, h0, ht⟩ := tails_look hs.ok hd hk e he
    split at h
    · rename_i hz; simp at hz
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨v, hv, hw⟩ := hr _ _ _ _ _ _ hs hx _ he
      refine orNot_ev (ev_method hv evl_nil ?_)
      rcases same_list hs.ok hw hd hk with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl, rfl, _⟩ <;> simp [method, J.isNull]
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨v, hv, hw⟩ := hr _ _ _ _ _ _ hs hx _ h0
      obtain ⟨vs, rfl, hl, hw⟩ := ht v hw
      refine orNot_ev (ev_method hv (evl_one ev_int) ?_)
      have : w.isNull = (vs[(tails e).2]?).isNone := by
        rw [Bool.eq_iff_iff, null_iff]; simp only [Option.isNone_iff_eq_none, List.getElem?_eq_none_iff]
        rcases same_list hs.ok hw hd hk with ⟨rfl, e'⟩ | ⟨_, _, _, _, _, _, _, _, rfl, e', _⟩
        · simp at e'; simp [e']
        · simp only [Val.list.injEq] at e'; have := congrArg List.length e'; simp at this; simp; omega
      rw [this]; simp [method]
  · rename_i hk
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨v, hv, hw⟩ := hr _ _ _ _ _ _ hs hx _ he
    refine orNot_ev (ev_method hv evl_nil ?_)
    rcases same_map hs.ok hw hd hk with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl, _⟩ <;> simp [method, J.isNull]
  · cases h

/-! ## Fields -/

/-- What `ty` says of a field. -/
theorem ty_mem {f u} (h : ty c (.mem e f) = some u) (ht : ty c e = some t) (hd : c.data t = some d) :
    (∃ k fs, (k, fs) ∈ d.ctors ∧ fs.lookup f = some u ∧ ∀ k0 ns, c.known t d e = some (k0, ns) → k = k0) ∧
    (c.known t d e = none → ∀ k fs u', (k, fs) ∈ d.ctors → fs.lookup f = some u' → u' = u) := by
  rw [ty.eq_def] at h
  simp only [ht, hd, Option.bind_eq_bind, Option.bind_some] at h
  split at h <;> try cases h
  rename_i u0 us hu
  split at h <;> cases h
  rename_i hall
  have hm : u ∈ (u :: us) := .head _
  rw [← hu] at hm
  simp only [List.mem_filterMap] at hm
  obtain ⟨⟨k, fs⟩, hm, hf⟩ := hm
  cases hk : c.known t d e with
  | none =>
    rw [hk] at hm hu
    refine ⟨⟨k, fs, hm, hf, nofun⟩, fun _ k' fs' u' hm' hf' => ?_⟩
    have : u' ∈ (u :: us) := by rw [← hu]; exact List.mem_filterMap.2 ⟨_, hm', hf'⟩
    rcases List.mem_cons.1 this with rfl | h
    · rfl
    · simpa using List.all_eq_true.1 hall _ h
  | some kn =>
    obtain ⟨k0, ns⟩ := kn
    rw [hk] at hm
    simp only [List.mem_filter, beq_iff_eq] at hm
    exact ⟨⟨k, fs, hm.1, hf, fun k1 _ e => by cases e; exact hm.2⟩, nofun⟩

/-! ## Patterns -/

/-- Field `f` of `v`, by its name in Lean. -/
def _root_.Leanto.Backend.Rust.Tree.W.at (W : Tree.W) (v : Val) (f : String) : Val := match v with
  | .some v => v | .data _ vs => (vs.lookup (W.field f)).getD .unit | _ => .unit
/-- The names `ns` of fields of `v`, with their values. -/
def binds (W : Tree.W) (v : Val) (ns : List (String × String)) : Model.Env := ns.map fun (f, y) => (y, W.at v f)

omit [JHost] in
/-- A value has the fields of its constructor. -/
theorem field_at (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) (ht : tagged d) {k fs} (hk : d.ctors.lookup k = some fs) (hi : Is d k w)
    {f u} (hf : fs.lookup f = some u) : ∃ j, part f w = some j ∧ Same W u j (W.at v f) := by
  have F := W.fine hW hd
  have hm := lookup_mem hk
  rcases ht with ho | ⟨hp, hs⟩
  · obtain ⟨n, k', f', u', hc⟩ := F.opt ho
    have hn := F.ctors; rw [hc] at hn; simp at hn
    rw [Is, ite_eq_left ho, hc] at hi; simp at hi
    rw [hc] at hm; simp at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hf
    · rcases same_opt hW h hd ho with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, hc', rfl, rfl, hj⟩
      · simp [hn] at hi
      · rw [hc] at hc'; simp at hc'
        obtain ⟨_, _, rfl, rfl⟩ := hc'
        simp only [List.lookup] at hf; split at hf <;> cases hf
        rename_i e; exact ⟨_, by simp [part, List.lookup, e], hj⟩
  · obtain ⟨k', fs', js, vs, h1, h2, rfl, rfl, h3⟩ := is_union hW h hd hp hs
    have := (h3 k).1 hi; subst this
    rw [hk] at h1; cases h1
    obtain ⟨n1, n2, n3⟩ := F.names _ _ hm
    obtain ⟨j, v, a, b, e⟩ := field_get h2 n1 n2 hf
    have hne : (f == "tag") = false := by
      simp only [beq_eq_false_iff_ne]; rintro rfl; exact n3 (List.mem_map_of_mem (f := (·.1)) (lookup_mem hf))
    exact ⟨j, by simp only [part, List.lookup, hne]; exact a, by simp only [Tree.W.at, b, Option.getD_some]; exact e⟩

omit [JHost] in
theorem map_same {α β} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by rw [List.filterMap_cons, List.filterMap_cons, h a (.head _), map_same fun a ha => h a (.tail _ ha)]
omit [JHost] in
theorem fields_named {g : String → String} : ∀ {fs : List (String × Ty)} {ns : List (String × String)}, (ns.map (·.1)).Sublist (fs.map (·.1)) → (fs.map (·.1)).Nodup →
    (fs.filterMap fun (f, _) => (ns.lookup f).map fun y => (g f, y)) = ns.map fun (f, y) => (g f, y)
  | [], ns, h, _ => by simp at h; subst h; rfl
  | (f, u) :: fs, ns, h, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn h
    have skip : ∀ {ns : List (String × String)}, (ns.map (·.1)).Sublist (fs.map (·.1)) → ns.lookup f = none := by
      intro ns h; rw [List.lookup_eq_none_iff]; intro p hp
      exact bne_iff_ne.2 fun e => hn.1 (e ▸ h.subset (List.mem_map_of_mem (f := (·.1)) hp))
    match ns, h with
    | [], _ => simp
    | (f', y) :: ns, h =>
      by_cases e : f' = f
      · subst e
        have h' : (ns.map (·.1)).Sublist (fs.map (·.1)) := by simpa using h
        simp only [List.filterMap_cons, List.lookup, beq_self_eq_true, Option.map_some, List.map_cons, List.cons.injEq, true_and]
        rw [← fields_named h' hn.2]
        refine map_same fun p hp => ?_
        have : (p.1 == f') = false := by
          simp only [beq_eq_false_iff_ne]; rintro e; exact hn.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hp)
        simp only [this]
      · have h' : (((f', y) :: ns).map (·.1)).Sublist (fs.map (·.1)) := by
          simp only [List.map_cons] at h ⊢
          cases h with
          | cons _ h => exact h
          | cons_cons => exact absurd rfl e
        simp only [List.filterMap_cons, skip h', Option.map_none]; exact fields_named h' hn.2
omit [JHost] in
theorem fields_values {vs : List (String × Val)} : ∀ {ns : List (String × String)}, (∀ p ∈ ns, (vs.lookup (W.field p.1)).isSome) →
    (ns.map fun (f, y) => (W.field f, y)).mapM (m := Option) (fun (f, x) => (vs.lookup f).map fun v => (x, v)) = some (binds W (.data p vs) ns)
  | [], _ => rfl
  | (f, y) :: ns, h => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h _ (.head _))
    simp only [List.map_cons, List.mapM_cons, hv, Option.map_some, Option.bind_eq_bind, Option.bind_some,
      fields_values (p := p) fun q hq => h q (.tail _ hq), binds, Tree.W.at, Option.getD_some]; rfl

omit [JHost] in
theorem one_of {α β} {g : α → β} : ∀ {l : List α} {a b}, (l.map g).Nodup → a ∈ l → b ∈ l → g a = g b → a = b
  | x :: l, a, b, hn, ha, hb, e => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with ea | ha <;> rcases List.mem_cons.1 hb with eb | hb
    · rw [ea, eb]
    · exact absurd (List.mem_map.2 ⟨b, hb, by rw [← e, ea]⟩) hn.1
    · exact absurd (List.mem_map.2 ⟨a, ha, by rw [e, eb]⟩) hn.1
    · exact one_of hn.2 ha hb e
/-- A pattern tells what the constructor is, and names its fields. -/
theorem pattern_ok (hs : State W c ρ σ) (h : Same W t w v) (hd : W.data t = some d) (ht : tagged d) {k fs} (hk : d.ctors.lookup k = some fs)
    {ns : List (String × String)} (hn : (ns.map (·.1)).Sublist (fs.map (·.1))) :
    (Is d k w → Pat.run v (c.pattern d k ns) = some (some (binds W v ns))) ∧ (¬ Is d k w → Pat.run v (c.pattern d k ns) = some none) := by
  have hW := hs.ok
  have F := W.fine hW hd
  have hm := lookup_mem hk
  have hf : c.field = W.field := by rw [← hs.w]; rfl
  rcases ht with ho | ⟨hp, hu⟩
  · obtain ⟨n, k', f', u', hc⟩ := F.opt ho
    have hnk := F.ctors; rw [hc] at hnk; simp at hnk
    simp only [Is, Cx.pattern, ho, hc, ite_true, beq_self_eq_true, List.head?_cons, Option.map_some]
    rw [hc] at hm; simp at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at hn; subst hn
      rcases same_opt hW h hd ho with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, hc', rfl, rfl, hj⟩ <;> simp [Pat.run, binds]
    · have hnk' : (some n == some k) = false := by simp [hnk]
      simp only [hnk', Bool.false_eq_true, ite_false, Option.some.injEq, hnk, iff_false]
      rcases same_opt hW h hd ho with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, hc', rfl, rfl, hj⟩
      · simp [Pat.run]
      · match ns, hn with
        | [], _ => simp [Pat.run, binds]
        | [(_, y)], _ => simp [Pat.run, binds, Tree.W.at]
        | _ :: _ :: _, hn => have := hn.length_le; simp at this
  · obtain ⟨k', fs', js, vs, h1, h2, rfl, rfl, h3⟩ := is_union hW h hd hp hu
    have hko : (d.kind == .opt) = false := by simp [hp.1]
    rw [h3 k]
    have inj : W.ctor d k = W.ctor d k' → k = k' := by
      intro e
      simp only [Tree.W.ctor] at e
      have e := List.append_cancel_left e; simp only [List.cons.injEq, and_true] at e
      have hv := F.variants
      exact congrArg Prod.fst (one_of (g := fun p => W.variant p.1) hv hm (lookup_mem h1) e)
    simp only [Cx.pattern, hko, Bool.false_eq_true, ite_false, hk, ctor_eq hs]
    split
    · rename_i e; cases e
      simp at hn; subst hn
      refine ⟨?_, fun hne => ?_⟩
      · rintro rfl; simp [Pat.run, binds]
      · simp only [Pat.run]; rw [ite_eq_right fun e => hne (inj e)]
    · rename_i e; cases e
    · rename_i e; cases e
      obtain ⟨n1, n2, n3⟩ := F.names _ _ hm
      refine ⟨?_, fun hne => ?_⟩
      · rintro rfl
        rw [hk] at h1; cases h1
        simp only [Pat.run, ite_true, hf]
        rw [fields_named (g := W.field) hn n1, fields_values (p := W.ctor d k)]; rfl
        intro p hp
        have : p.1 ∈ fs.map (·.1) := hn.subset (List.mem_map_of_mem (f := (·.1)) hp)
        obtain ⟨⟨f, u⟩, hq, e⟩ := List.mem_map.1 this
        dsimp only at e; subst e
        obtain ⟨_, _, _, h, _⟩ := field_get h2 n1 n2 (lookup_of_mem n1 hq)
        rw [h]; rfl
      · simp only [Pat.run]; rw [ite_eq_right fun e => hne (inj e)]

end Leanto.Backend.Rust.Tree
