import Leanto.Backend.Rust.RustNameProof
import Leanto.Backend.Rust.RustFieldProof
/-!
# Every expression means what the proved tree means

The forms that are left (`if`, structure updates, comparisons of characters and machine numbers, calls), and the theorem that
joins all of them: `ex_does`.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Read Model
attribute [local instance] rustLang

variable [JHost] {W : W} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {d : Data} {e : JE} {w : J} {v : Val}

/-! ## Conditions -/

theorem cond_if (hr : Good W K M r) (hs : State W c ρ σ) {q a b x} (h : exIf r c t q a b = some x) : Does W K M ρ σ t (.cond q a b) x := by
  simp only [exIf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, h1, y, h2, z, h3, rfl⟩ := h
  exact if_does hs.ok (hr _ _ _ _ _ _ hs h1) (fun hq => hr _ _ _ _ _ _ (learn_ok hs hq) h2) (fun hq => hr _ _ _ _ _ _ (learn_ok hs hq) h3)
theorem cond_does (hr : Good W K M r) (hs : State W c ρ σ) {q a b x} (h : exCond r c t q a b = some x) : Does W K M ρ σ t (.cond q a b) x := by
  unfold exCond at h
  split at h
  · rename_i x0 k yes hq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fs, d, c'⟩, hn, a', ha, h⟩ := h
    dsimp only at ha h
    split at h
    · exact cond_if hr hs h
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨y, hy, z, hz, rfl⟩ := h
      simp only [on, Option.bind_eq_bind, Option.bind_eq_some_iff] at hy
      obtain ⟨t0, ht0, hy⟩ := hy
      intro w hw; cases hw with | @cond _ _ _ u _ hw hw' =>
      obtain ⟨w0, hw0, htest⟩ := test_ok hs (norm_means hw) hq
      obtain ⟨v0, e0, s0⟩ := hr _ _ _ _ _ _ hs hy _ hw0
      obtain ⟨t', p, cs, tk, ht', hd, hp, hl, _, n1, n2, n3, n4⟩ := name_eq hs hn
      rw [ht0] at ht'; cases ht'
      obtain ⟨tg, hi⟩ := htest _ _ _ ht0 hd s0
      have sub : ((fs.filter fun f => uses f.2 a').map (·.1)).Sublist (cs.map (·.1)) := n1 ▸ List.filter_sublist.map _
      have pat := pattern_ok hs s0 hd tg hl sub
      by_cases hu : u = yes
      · have hst := name_state hs hn hw0 ht0 s0 tg (hi.2 hu)
        have he : (if yes = true then a else b) = if u = true then a else b := by rw [hu]
        obtain ⟨v, e1, s1⟩ := hr _ _ _ _ _ _ hst ha w (by rw [he]; exact hw')
        refine ⟨v, ev_ifLet' e0 (pat.1 (hi.2 hu)) (drop_unused e1 fun y hy => ?_), s1⟩
        cases e : σ.lookup y with
        | none => rfl
        | some => exact absurd (hs.taken y (by simp [e])) (n3 y hy).1
      · have hu' : u = !yes := by cases u <;> cases yes <;> simp_all
        have he : (if yes = true then b else a) = if u = true then a else b := by rw [hu']; cases yes <;> rfl
        obtain ⟨v, e1, s1⟩ := hr _ _ _ _ _ _ (learn_ok hs (hu' ▸ hw)) hz w (by rw [he]; exact hw')
        exact ⟨v, ev_ifLet e0 (pat.2 fun h => hu (hi.1 h)) e1, s1⟩
  · exact cond_if hr hs h

/-! ## Structure updates -/

/-- The fields that an update gives, of `ts`. -/
def news (l : List (String × JE)) (ts : List (String × Ty)) : List (String × Ty × JE) := ts.filterMap fun (f, t) => (l.lookup f).map fun e => (f, t, e)
theorem des_lookup : ∀ {fs : List String} {es ws f e}, DEvs K ρ es ws → (fs.zip es).lookup f = some e → ∃ w, (fs.zip ws).lookup f = some w ∧ DEv K ρ e w
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, _, _, _, _, .nil, h => by simp at h
  | f' :: fs, _, _, f, e, .cons h1 h2, h => by
    simp only [List.zip_cons_cons, List.lookup] at h ⊢
    split at h
    · cases h; rename_i he; exact ⟨_, rfl, h1⟩
    · rename_i he; exact des_lookup h2 h
theorem des_none : ∀ {fs : List String} {es ws f}, DEvs K ρ es ws → (fs.zip es).lookup f = none → (fs.zip ws).lookup f = none
  | [], _, _, _, _, _ => by simp
  | _ :: _, _, _, _, .nil, _ => by simp
  | f' :: fs, _, _, f, .cons h1 h2, h => by
    simp only [List.zip_cons_cons, List.lookup] at h ⊢
    split at h
    · cases h
    · exact des_none h2 h
/-- A field `f`, of type `u`, that both sides change to the same value, or neither does. -/
def Both (W : Tree.W) (nw : List (String × J)) (nv : List (String × Val)) (f : String) (u : Ty) : Prop :=
  nw.lookup f = none ∧ nv.lookup (W.field f) = none ∨ ∃ w v, nw.lookup f = some w ∧ nv.lookup (W.field f) = some v ∧ Same W u w v
theorem news_does (hr : Good W K M r) (hs : State W c ρ σ) {fs : List String} {es : List JE} {ws : List J} (he : DEvs K ρ es ws) : ∀ {ts : List (String × Ty)} {as}, (ts.map (W.field ·.1)).Nodup →
    all (r c) ((news (fs.zip es) ts).map (·.2.1)) ((news (fs.zip es) ts).map (·.2.2)) = some as →
    ∃ vs, EvalsL M σ as vs ∧ (news (fs.zip es) ts).length = vs.length ∧ ∀ f u, (f, u) ∈ ts → Both W (fs.zip ws) (((news (fs.zip es) ts).map (W.field ·.1)).zip vs) f u
  | [], _, _, h => by cases h; exact ⟨[], evl_nil, rfl, nofun⟩
  | (f, u) :: ts, as, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have hsub : ∀ {vs : List Val}, (((news (fs.zip es) ts).map (W.field ·.1)).zip vs).lookup (W.field f) = none := fun {vs} => zip_none fun hm => hn.1 (by
      obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
      simp only [news, List.mem_filterMap, Option.map_eq_some_iff] at hp
      obtain ⟨⟨f', u'⟩, hm', _, _, rfl⟩ := hp
      exact List.mem_map.2 ⟨_, hm', e⟩)
    have hne : ∀ f' u', (f', u') ∈ ts → (W.field f' == W.field f) = false := fun f' u' hm => by
      simp only [beq_eq_false_iff_ne]; exact fun e => hn.1 (List.mem_map.2 ⟨_, hm, e⟩)
    cases hl : (fs.zip es).lookup f with
    | none =>
      have hnew : news (fs.zip es) ((f, u) :: ts) = news (fs.zip es) ts := by simp [news, hl]
      rw [hnew] at h ⊢
      obtain ⟨vs, h1, h2, h3⟩ := news_does hr hs he hn.2 h
      refine ⟨vs, h1, h2, fun f' u' hm => ?_⟩
      rcases List.mem_cons.1 hm with e | hm
      · cases e; exact .inl ⟨des_none he hl, hsub⟩
      · exact h3 f' u' hm
    | some e =>
      have hnew : news (fs.zip es) ((f, u) :: ts) = (f, u, e) :: news (fs.zip es) ts := by simp [news, hl]
      rw [hnew] at h ⊢
      simp only [List.map_cons, all, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, xs, hxs, rfl⟩ := h
      obtain ⟨w, hw, hd⟩ := des_lookup he hl
      obtain ⟨v, e1, s1⟩ := hr _ _ _ _ _ _ hs hx _ hd
      obtain ⟨vs, h1, h2, h3⟩ := news_does hr hs he hn.2 hxs
      refine ⟨v :: vs, evl_cons e1 h1, by simp [h2], fun f' u' hm => ?_⟩
      rcases List.mem_cons.1 hm with e' | hm
      · cases e'; exact .inr ⟨w, v, hw, by simp [List.lookup], s1⟩
      · have := h3 f' u' hm
        simp only [Both, List.map_cons, List.zip_cons_cons, List.lookup, hne f' u' hm] at this ⊢; exact this
omit [JHost] in
theorem both_same {nw nv} : ∀ {ts : List (String × Ty)} {js vs}, SameL W (ts.map (·.2)) js vs → (∀ f u, (f, u) ∈ ts → Both W nw nv f u) →
    ∃ js' vs', SameL W (ts.map (·.2)) js' vs' ∧ override ((ts.map (·.1)).zip js) nw = (ts.map (·.1)).zip js' ∧
      update ((ts.map (W.field ·.1)).zip vs) nv = (ts.map (W.field ·.1)).zip vs'
  | [], _, _, .nil, _ => ⟨[], [], .nil, rfl, rfl⟩
  | (f, u) :: ts, _, _, .cons h1 h2, hb => by
    obtain ⟨js', vs', a, b, d⟩ := both_same h2 fun f u hm => hb f u (.tail _ hm)
    rcases hb f u (.head _) with ⟨e1, e2⟩ | ⟨w, v, e1, e2, h⟩
    · refine ⟨_ :: js', _ :: vs', .cons h1 a, ?_, ?_⟩
      · simp only [override, List.map_cons, List.zip_cons_cons, e1, Option.getD_none] at b ⊢; rw [b]
      · simp only [update, List.map_cons, List.zip_cons_cons, e2, Option.getD_none] at d ⊢; rw [d]
    · refine ⟨w :: js', v :: vs', .cons h a, ?_, ?_⟩
      · simp only [override, List.map_cons, List.zip_cons_cons, e1, Option.getD_some] at b ⊢; rw [b]
      · simp only [update, List.map_cons, List.zip_cons_cons, e2, Option.getD_some] at d ⊢; rw [d]
omit [JHost] in
/-- With every field given, the old ones don't matter. -/
theorem update_all : ∀ {fs : List String} {vs ns : List Val}, fs.Nodup → vs.length = fs.length → ns.length = fs.length → update (fs.zip vs) (fs.zip ns) = fs.zip ns
  | [], _, _, _, _, _ => rfl
  | f :: fs, v :: vs, n :: ns, hn, h1, h2 => by
    simp only [List.nodup_cons] at hn
    have ih := update_all (vs := vs) (ns := ns) hn.2 (by simpa using h1) (by simpa using h2)
    simp only [update, List.zip_cons_cons, List.map_cons, List.lookup, beq_self_eq_true, Option.getD_some, List.cons.injEq, true_and] at ih ⊢
    refine Eq.trans (List.map_congr_left fun p hp => ?_) ih
    have : (p.1 == f) = false := by
      simp only [beq_eq_false_iff_ne]; rintro e; exact hn.1 (e ▸ (List.of_mem_zip hp).1)
    simp only [this]
omit [JHost] in
theorem news_all {l : List (String × JE)} : ∀ {ts : List (String × Ty)}, (news l ts).length ≤ ts.length ∧ ((news l ts).length = ts.length → (news l ts).map (·.1) = ts.map (·.1))
  | [] => ⟨Nat.le_refl _, fun _ => rfl⟩
  | (f, u) :: ts => by
    obtain ⟨h1, h2⟩ := news_all (l := l) (ts := ts)
    cases hl : l.lookup f with
    | none =>
      have : news l ((f, u) :: ts) = news l ts := by simp [news, hl]
      rw [this]; simp only [List.length_cons]; exact ⟨by omega, fun h => by omega⟩
    | some e =>
      have : news l ((f, u) :: ts) = (f, u, e) :: news l ts := by simp [news, hl]
      rw [this]; simp only [List.length_cons, List.map_cons]; exact ⟨by omega, fun h => by rw [h2 (by omega)]⟩
theorem ev_update {p fs b vs old} (h : EvalsL M σ (fs.map (·.2)) vs) (hb : Evals M σ b (.data p old)) :
    Evals M σ (.struct p fs (some b)) (.data p (update old ((fs.map (·.1)).zip vs))) := by
  refine ev_step (andL h (k := fun n (vs, σ) => next (eval n M σ b) fun v ρ => match v with
        | .data q old => if p = q then .some (.val (.data p (update old ((fs.map (·.1)).zip vs))) ρ) else Option.none
        | _ => Option.none) ?_) fun _ => by
    rw [eval]; exact congrArg _ (funext fun p => next_same fun v _ => by cases v <;> rfl)
  exact andV hb (k := fun _ v ρ => match v with
        | .data q old => if p = q then .some (.val (.data p (update old ((fs.map (·.1)).zip vs))) ρ) else Option.none
        | _ => Option.none) (.const (by simp))
theorem spread_does (hr : Good W K M r) (hs : State W c ρ σ) {fs es x} (h : exSpread r c t e fs es = some x) : Does W K M ρ σ t (.spread e fs es) x := by
  simp only [exSpread, Option.bind_eq_bind, Option.bind_eq_some_iff, hs.data] at h
  obtain ⟨d, hd, h⟩ := h
  have F := W.fine hs.ok hd
  split at h <;> try cases h
  rename_i k ts hsh hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨as, ha, b, hb, rfl⟩ := h
  have hp : plain d := F.shape.2 (by rw [hsh]; nofun)
  obtain ⟨n1, n2, n3⟩ := F.names k ts (by simp [hc])
  have hf : c.field = W.field := by rw [← hs.w]; rfl
  intro w hw; cases hw with | spread he _ hes =>
  obtain ⟨v0, e0, s0⟩ := hr _ _ _ _ _ _ hs hb _ he
  rcases same_plain s0 hd hp (not_bool hs.ok hd (by rw [hsh]; nofun)) with ⟨_, _, _, _, h', _⟩ | ⟨_, h', _⟩ | ⟨_, _, js, vs, _, hc', hj, e', rfl⟩ | ⟨_, _, _, _, h', _⟩
  · rw [hsh] at h'; cases h'
  · rw [hsh] at h'; cases h'
  · rw [hc] at hc'; simp at hc'; obtain ⟨_, rfl⟩ := hc'
    cases e'
    obtain ⟨nv, h1, h2, h3⟩ := news_does hr hs hes n2 ha
    obtain ⟨js', vs', a, b', d'⟩ := both_same hj h3
    have hl : as.length = (news (fs.zip es) ts).length := by have := all_length ha; rwa [List.length_map] at this
    refine ⟨.data (base d) ((ts.map (W.field ·.1)).zip vs'), ?_, by rw [b']; exact .struct hd hp hsh hc a⟩
    have z1 : ((((news (fs.zip es) ts).map (W.field ·.1)).zip as).map (·.2)) = as := List.map_snd_zip (by rw [List.length_map]; omega)
    have z2 : ((((news (fs.zip es) ts).map (W.field ·.1)).zip as).map (·.1)) = (news (fs.zip es) ts).map (W.field ·.1) := List.map_fst_zip (by rw [List.length_map]; omega)
    rw [← d', hf]
    show Evals M σ (.struct (base d) (((news (fs.zip es) ts).map (W.field ·.1)).zip as) (if (news (fs.zip es) ts).length == ts.length then none else some b)) _
    split
    · rename_i hlen; have hlen := eq_of_beq hlen
      have hnames : (news (fs.zip es) ts).map (W.field ·.1) = ts.map (W.field ·.1) := by
        have := congrArg (List.map W.field) (news_all.2 hlen); rwa [List.map_map, List.map_map] at this
      have hvl := hj.length
      rw [hnames, update_all n2 (by simp at hvl ⊢; omega) (by simp; omega), ← hnames]
      have := ev_struct (M := M) (σ := σ) (p := base d) (fs := ((news (fs.zip es) ts).map (W.field ·.1)).zip as) (vs := nv) (by rw [z1]; exact h1)
      rwa [z2] at this
    · have := ev_update (M := M) (σ := σ) (p := base d) (fs := ((news (fs.zip es) ts).map (W.field ·.1)).zip as) (vs := nv) (by rw [z1]; exact h1) e0
      rwa [z2] at this
  · rw [hsh] at h'; cases h'

/-! ## Characters and machine numbers compared -/

omit [JHost] in
theorem same_num {n : Nat} (h : Same W t (.num n) v) : (t = .char ∧ n.isValidChar ∧ v = .chr n) ∨ ∃ k, t = .u k ∧ n < 2 ^ k ∧ v = .u k n := by
  cases h with
  | chr h => exact .inl ⟨rfl, h, rfl⟩
  | u h => exact .inr ⟨_, rfl, h, rfl⟩
/-- `v` is the number `n` as a comparison has it: of type `t`, or as a `u64`. `lit`: it may be a literal. -/
inductive Side (l : Bool) (n : Nat) : Bool → Ty → Val → Prop where
  | chr : Side l n false .char (.chr n)
  | u {k : Nat} : Side l n false (.u k) (.u k n)
  | lit {k : Nat} : l = true → n < 2 ^ k → Side l n false (.u k) (.lit n)
  | wide {t : Ty} : Side l n true t (.u 64 n)
  | wideL {t : Ty} : l = true → n < 2 ^ 64 → Side l n true t (.lit n)
theorem num_does (hr : Good W K M r) (hs : State W c ρ σ) {wide x} {n : Nat} (h : exNum r c t wide e = some x) (he : DEv K ρ e (.num n))
    (ht : wide = false → isNum e = false → ty c e = some t) : ∃ v, Evals M σ x v ∧ Side (isNum e) n wide t v := by
  unfold exNum at h; split at h
  · cases he
    split at h
    · split at h <;> cases h
      rename_i hw hl; subst hw; exact ⟨_, ev_int, .wideL rfl hl⟩
    · rename_i hw; simp at hw; subst hw
      split at h
      · cases h; exact ⟨_, ev_chr, .chr⟩
      · split at h <;> cases h
        rename_i hl; exact ⟨_, ev_int, .lit rfl hl⟩
      · cases h
  · rename_i hne
    have hi : isNum e = false := by cases e <;> first | rfl | exact absurd rfl (hne _ _)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨t', ht', x, hx, h⟩ := h
    obtain ⟨v, e1, s1⟩ := hr _ _ _ _ _ _ hs hx _ he
    split at h
    · rename_i hw; subst hw
      rcases same_num s1 with ⟨rfl, hv, rfl⟩ | ⟨k, rfl, hk, rfl⟩
      · cases h
        have := cast_ev (k := 64) (by decide) (.inl rfl) e1
        rw [Nat.mod_eq_of_lt (by unfold Nat.isValidChar at hv; omega)] at this
        exact ⟨_, this, .wide⟩
      · simp only at h; split at h <;> cases h
        rename_i h64
        have := cast_ev (k := 64) (by decide) (.inr ⟨_, rfl⟩) e1
        rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) h64))] at this
        exact ⟨_, this, .wide⟩
    · rename_i hw; simp at hw; subst hw
      cases h
      have := ht rfl hi; rw [ht'] at this; cases this
      rcases same_num s1 with ⟨rfl, hv, rfl⟩ | ⟨k, rfl, hk, rfl⟩
      · exact ⟨_, e1, .chr⟩
      · exact ⟨_, e1, .u⟩
omit [JHost] in
theorem like_u' {k n m : Nat} (h : n < 2 ^ k) : like (.u k m) (.lit n) = some (.u k n) := by
  by_cases hk : k = 0
  · subst hk; simp at h; subst h; simp [like]
  · exact like_u hk h
omit [JHost] in
theorem side_bin {l l' m n wide t v v'} (o : Cmp) (no : Bool) (hl : l = false ∨ l' = false) (h : Side l m wide t v) (h' : Side l' n wide t v') :
    binop (sign o no) v v' = some (.bool (o.run m n != no)) := by
  have u : ∀ k, binop (sign o no) (.u k m) (.u k n) = some (.bool (o.run m n != no)) := by
    intro k
    cases o <;> cases no <;> simp [binop, like, sign, Model.compare, Cmp.run] <;> (try rw [Bool.eq_iff_iff]; simp; omega)
  cases h with
  | chr => cases h' with
    | chr => cases o <;> cases no <;> simp [binop, like, sign, Model.compare, Cmp.run] <;> (try rw [Bool.eq_iff_iff]; simp; omega)
  | u => cases h' with
    | u => exact u _
    | lit _ h => rw [← u]; unfold binop; rw [like_u' h]; rfl
  | lit e h => cases h' with
    | u => rw [← u]; unfold binop; rw [like_u' h]; rfl
    | lit e' _ => rcases hl with h | h <;> simp_all
  | wide => cases h' with
    | wide => exact u _
    | wideL _ h => rw [← u 64]; unfold binop; rw [like_u' h]; rfl
  | wideL e h => cases h' with
    | wide => rw [← u 64]; unfold binop; rw [like_u' h]; rfl
    | wideL e' _ => rcases hl with h | h <;> simp_all
theorem cmp_does (hr : Good W K M r) (hs : State W c ρ σ) {o no a b x m n} (h : exCmp r c o no a b = some x) (ha : DEv K ρ a (.num m)) (hb : DEv K ρ b (.num n)) :
    Evals M σ x (.bool (o.run m n != no)) := by
  simp only [exCmp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, h⟩ := h
  split at h; · cases h
  rename_i hnn
  have hnn : isNum a = false ∨ isNum b = false := by simpa [← Bool.not_eq_true, Classical.or_iff_not_imp_left] using hnn
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, h1, y, h2, rfl⟩ := h
  have tyn : ∀ {e : JE}, isNum e = false → tyN c e = ty c e := fun {e} h => by cases e <;> first | rfl | cases h
  have some_ty : ∀ {e : JE} {t wide x}, isNum e = false → exNum r c t wide e = some x → ∃ u, ty c e = some u := fun {e t wide x} hi h => by
    unfold exNum at h; split at h
    · cases hi
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h; obtain ⟨u, hu, _⟩ := h; exact ⟨u, hu⟩
  have ta : isNum a = false → ty c a = some t := fun hi => by
    obtain ⟨u, hu⟩ := some_ty hi h1
    rw [tyn hi, hu] at ht; rw [hu]; exact ht
  have tb : wideOf c t a b = false → isNum b = false → ty c b = some t := fun hw hi => by
    obtain ⟨u, hu⟩ := some_ty hi h2
    rw [hu]
    unfold wideOf at hw; rw [tyn hi, hu] at ht hw
    cases h : tyN c a with
    | none => rw [h] at ht; exact ht
    | some ta =>
      rw [h] at ht hw; cases ht
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hw; rw [hw.1]
  obtain ⟨v, e1, s1⟩ := num_does hr hs h1 ha fun _ => ta
  obtain ⟨v', e2, s2⟩ := num_does hr hs h2 hb tb
  exact ev_bin (by cases o <;> cases no <;> simp [sign]) e1 e2 (side_bin o no hnn s1 s2)

/-! ## Calls -/

/-- The functions of the file, and those of the host, do what those of the proved tree do. -/
structure World (W : Tree.W) (K : Calls) (M : Module) : Prop where
  noSome : M.fns.find? (·.name == "Some") = none
  call : ∀ f ws w g ts t vs, K f ws w → W.fns.lookup f = some g → W.sigs.lookup f = some (ts, t) → SameL W ts ws vs →
    (M.fns.find? (·.name == g)).isSome ∧ ∃ v, Gives (Model.call · M g vs) v ∧ Same W t w v
  host : ∀ k τ ws w vs, JHost.host k τ ws = some w → SameL W τ.uncurry.1 ws vs → ∃ v, M.host k vs = some v ∧ Same W τ.uncurry.2 w v
theorem call_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) {f es x} (ht : ty c (.call f es) = some t)
    (h : (do some (call [← c.fns.lookup f] (← all (r c) (← c.sigs.lookup f).1 es))) = some x) : Does W K M ρ σ t (.call f es) x := by
  intro w hw; cases hw with | call hd hk =>
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨g, hg, ⟨ts, t'⟩, hsig, xs, hx, rfl⟩ := h
  rw [ty.eq_def] at ht; simp only [hsig, Option.map_some, Option.some.injEq] at ht; subst ht
  obtain ⟨vs, h1, h2⟩ := all_does hr hs hx hd
  have e1 : c.fns = W.fns := by rw [← hs.w]; rfl
  have e2 : c.sigs = W.sigs := by rw [← hs.w]; rfl
  obtain ⟨h3, v, h4, h5⟩ := hM.call _ _ _ _ _ _ _ hk (e1 ▸ hg) (e2 ▸ hsig) h2
  have hn := (hs.reserved g (by
    simp only [Tree.W.reserved, List.mem_append]; exact .inl (.inr (List.mem_map_of_mem (f := (·.2)) (lookup_mem (e1 ▸ hg)))))).2
  refine ⟨v, ev_step (andL h1 (k := fun n (vs, σ') => (Model.call n M g vs).map (Ctl.val · σ')) ?_) fun _ => ?_, h5⟩
  · obtain ⟨n, h4⟩ := h4; exact ⟨n, fun i hi => by have := h4 i hi; dsimp only at this ⊢; rw [this]; rfl⟩
  · rw [call, eval.eq_def]; simp only [hn, h3, ite_true]
omit [JHost] in
theorem ev_host {y k xs vs} (h : σ.lookup y = some (.fn k)) (hs : EvalsL M σ xs vs) (hv : M.host k vs = some v) : Evals M σ (.call (.path [y]) xs) v :=
  ev_step (andL hs (k := fun _ (vs, σ') => (M.host k vs).map (Ctl.val · σ')) (.const (by dsimp only; rw [hv]; rfl))) fun _ => by
    rw [eval.eq_def]; simp only [h]
theorem host_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) {f u es x} (ht : ty c (.host (.var f) u es) = some t)
    (h : (do
      if c.unset.contains f then none
      let (y, t) ← c.vars.lookup f
      some (.call (.path [y]) (← all (r c) t.uncurry.1 es))) = some x) : Does W K M ρ σ t (.host (.var f) u es) x := by
  intro w hw; cases hw with | host hf hd hh _ =>
  split at h; · cases h
  rename_i hu
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨⟨y, τ⟩, hv, xs, hx, rfl⟩ := h
  have hv' : ty c (.var f) = some τ := by rw [ty.eq_def]; simp only [hv, Option.map_some]
  rw [ty.eq_def] at ht; simp only [hv', Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at ht; subst ht
  cases hf with | var hf =>
  obtain ⟨v, a, b⟩ := hs.vars _ _ _ _ hv (by simpa using hu) hf
  cases b with | fn =>
  obtain ⟨vs, h1, h2⟩ := all_does hr hs hx hd
  obtain ⟨v, h3, h4⟩ := hM.host _ _ _ _ _ hh h2
  exact ⟨v, ev_host a h1 h3, h4⟩

/-! ## All of them -/

theorem not_ok (hr : Good W K M r) (hs : State W c ρ σ) {x} (h : exNot r c e = some x) (hm : Means K c ρ (.not e) w) :
    ∃ b, w = .bool b ∧ Evals M σ x (.bool b) := by
  have plain : (∀ e0 s, e ≠ .eqs (.mem e0 "tag") s) → ∃ b, w = .bool !b ∧ DEv K ρ e (.bool b) := by
    intro hne
    rcases hm with hw | ⟨_, _, _, e, _⟩ | ⟨_, _, _, e, _⟩
    · cases hw with | not hw => exact ⟨_, rfl, hw⟩
    · cases e
    · cases e; exact absurd rfl (hne _ _)
  have opp : ∀ {o a b s t}, e = .prim o [a, b] → (t = .nat ∨ t = .int) → s ≠ "&&" ∧ s ≠ "||" → OpIs s o Opp → arith r c s t a b = some x →
      ∃ b, w = .bool b ∧ Evals M σ x (.bool b) := by
    intro o a b s t e ht hs' ho h9; subst e
    obtain ⟨b, rfl, hw⟩ := plain nofun
    obtain ⟨u, h1, b', e, rfl⟩ := arith_does hr hs ht hs' ho h9 hw
    cases e; exact ⟨_, rfl, h1⟩
  unfold exNot at h; split at h
  · obtain ⟨b, rfl, hw⟩ := plain nofun
    generalize hj : J.bool b = j at hw
    cases hw with | isNull hw =>
    cases hj; exact ⟨_, rfl, by have := null_does hr hs h hw; simpa using this⟩
  · rcases hm with hw | ⟨_, _, _, e, _⟩ | ⟨_, _, b, e, ht, rfl⟩
    · cases hw with | not hw => exact ⟨_, rfl, by have := tag_does hr hs h (.tag hw); simpa using this⟩
    · cases e
    · cases e; exact ⟨_, rfl, by have := tag_does hr hs h ht; simpa using this⟩
  · rename_i hne
    obtain ⟨b, rfl, hw⟩ := plain fun e0 s e => by cases e; exact hne _ rfl
    exact ⟨_, rfl, by have := is_does hr hs h hw; simpa using this⟩
  · obtain ⟨b, rfl, hw⟩ := plain nofun
    generalize hj : J.bool b = j at hw
    cases hw with | ncmp h1 h2 =>
    cases hj; exact ⟨_, rfl, by have := cmp_does hr hs h h1 h2; simpa using this⟩
  · exact opp rfl (.inl rfl) (by simp) no_natEq h
  · exact opp rfl (.inr rfl) (by simp) no_intEq h
  · exact opp rfl (.inl rfl) (by simp) no_natLt h
  · exact opp rfl (.inr rfl) (by simp) no_intLt h
  · exact opp rfl (.inl rfl) (by simp) no_natLe h
  · exact opp rfl (.inr rfl) (by simp) no_intLe h
  · obtain ⟨b, rfl, hw⟩ := plain nofun
    obtain ⟨_, e, h1⟩ := strEq_does hr hs h hw
    cases e; exact ⟨_, rfl, by simpa using h1⟩
  · rename_i hne _ _ _ _ _ _ _ _ _
    obtain ⟨b, rfl, hw⟩ := plain fun e0 s e => hne _ _ e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, h1, rfl⟩ := h
    obtain ⟨v, h2, h3⟩ := not_does hs.ok (hr _ _ _ _ _ _ hs h1) _ (.not hw)
    obtain ⟨_, e, rfl⟩ := same_boolTy hs.ok h3
    cases e; exact ⟨_, rfl, h2⟩

theorem form_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) {x} (ht : loose e = true ∨ ty c e = some t) (h : exForm r c t e = some x)
    (hw : Means K c ρ e w) : ∃ v, Evals M σ x v ∧ Same W t w v := by
  have dev : (∀ e0 s, e ≠ .eqs (.mem e0 "tag") s) → (∀ e', e ≠ .not e') → DEv K ρ e w := by
    intro h1 h2
    rcases hw with hw | ⟨_, _, _, e, _⟩ | ⟨_, _, _, e, _⟩
    · exact hw
    · exact absurd e (h1 _ _)
    · exact absurd e (h2 _)
  have bl : ∀ {b}, w = .bool b → t = boolTy → Evals M σ x (.bool b) → ∃ v, Evals M σ x v ∧ Same W t w v := by
    rintro b rfl rfl h; exact ⟨_, h, .bool⟩
  have hty : loose e = false → ty c e = some t := fun h => by rcases ht with h' | h'; rw [h] at h'; cases h'; exact h'
  unfold exForm at h; split at h
  · have hw := dev nofun nofun
    split at h; · cases h
    rename_i hu
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨y, t'⟩, hv, rfl⟩ := h
    have := hty rfl; rw [ty.eq_def] at this; simp only [hv, Option.map_some, Option.some.injEq] at this
    exact var_does hs hv (by simpa using hu) this.symm w hw
  · rename_i i nat
    have hw := dev nofun nofun
    have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
    exact big_does (r := r) (c := c) h w hw
  · have hw := dev nofun nofun
    split at h <;> cases h
    rename_i hv; simp at hv
    have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
    cases hw; exact ⟨_, ev_chr, .chr hv.2⟩
  · exact str_does hs h w (dev nofun nofun)
  · cases h
    have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
    cases dev nofun nofun; exact ⟨_, ev_bool hs _, .bool⟩
  · exact empty_does hs h w (dev nofun nofun)
  · exact obj_does hM.noSome hr hs h w (dev nofun nofun)
  · exact tuple_does hr hs h w (dev nofun nofun)
  · exact spread_does hr hs h w (dev nofun nofun)
  · exact mem_does hr hs (hty rfl) h w (dev nofun nofun)
  · exact idx_does hr hs (hty rfl) h w (dev nofun nofun)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this
    cases dev nofun nofun with | isNull h7 =>
    exact bl rfl this.symm (by simpa using null_does hr hs h h7)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this
    rcases hw with hw | ⟨_, _, b, e, hT, rfl⟩ | ⟨_, _, _, e, _⟩
    · have hw' := hw
      cases hw' with | eqs => exact bl rfl this.symm (by simpa using tag_does hr hs h (.tag hw))
    · cases e; exact bl rfl this.symm (by simpa using tag_does hr hs h hT)
    · cases e
  · rename_i hne
    have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this
    have hw := dev (fun e0 s e => by cases e; exact hne _ rfl) nofun
    have hw' := hw
    cases hw' with | eqs => exact bl rfl this.symm (by simpa using is_does hr hs h hw)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this
    cases dev nofun nofun with | ncmp h1 h2 =>
    exact bl rfl this.symm (by simpa using cmp_does hr hs h h1 h2)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this
    obtain ⟨b, e, h1⟩ := not_ok hr hs h hw
    exact bl e this.symm h1
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h
    exact and_does hs.ok (hr _ _ _ _ _ _ hs h1) (fun ha => hr _ _ _ _ _ _ (learn_ok hs ha) h2) w (dev nofun nofun)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h
    exact or_does hs.ok (hr _ _ _ _ _ _ hs h1) (fun ha => hr _ _ _ _ _ _ (learn_ok hs ha) h2) w (dev nofun nofun)
  · exact cond_does hr hs h w (dev nofun nofun)
  · exact call_does hM hr hs (hty rfl) h w (dev nofun nofun)
  · exact host_does hM hr hs (hty rfl) h w (dev nofun nofun)
  · cases h
  · exact op_does hr hs ht h w (dev nofun nofun)

/-- An expression's Rust gives what the expression gives. -/
theorem ex_does (hM : World W K M) : ∀ n, Good W K M (ex n)
  | 0 => fun _ _ _ _ _ _ _ h => by cases h
  | n + 1 => fun c t e x ρ σ hs h w hw => by
    simp only [ex] at h; split at h <;> try cases h
    rename_i ht; simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
    exact form_does hM (ex_does hM n) hs ht h (norm_means hw)

end Leanto.Backend.Rust.Tree
