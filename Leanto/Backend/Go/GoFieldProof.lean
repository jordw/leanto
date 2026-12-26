import Leanto.Backend.Go.GoOpTree
/-!
# Fields, and what tests ask

Reading a field, which constructor a value has, whether it is `nil`, and comparisons.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open RuntimeGo
open Check.Read Model
attribute [local instance] goLang

variable [JHost] {W : W} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t u : Ty} {d : Data} {e : JE} {w : J} {v : Val}
  {s : Out} {sure : Bool}

/-! ## Names -/

omit [JHost] in
theorem State.field (hs : State W c ρ σ) : c.field = W.field := by rw [← hs.w]; rfl
omit [JHost] in
theorem State.ctor (hs : State W c ρ σ) (d k) : c.ctor d k = W.ctor d k := by rw [← hs.w]; rfl
omit [JHost] in
theorem list_names (hW : W.ok = true) : W.field "head" = "Head" ∧ W.field "tail" = "Tail" := by
  simp only [Tree.W.ok, Bool.and_eq_true, beq_iff_eq] at hW; exact hW.1
omit [JHost] in
/-- What holds in every state that is known as `c` says holds after more statements too. -/
theorem has_state (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {x} (h : ∀ σ', State W c ρ σ' → (∀ y ∈ c.taken, σ'.lookup y = σ.lookup y) → Evals M σ' x v) :
    Has M s σ x v := fun _ hm => h _ (hs.more (hm.less hl)) fun _ hy => hm.lookup (hl _ hy)
omit [JHost] in
/-- A name of no variable. -/
theorem has_name (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {y} (hy : y ∈ W.reserved) (hv : global y = some v) : Has M s σ (.id y) v :=
  has_state hs hl fun _ hs' _ => ev_name (hs'.unbound hy) hv
omit [JHost] in
theorem lits {y} (h : y ∈ ["true", "false", "nil", "_"]) : y ∈ W.reserved := by
  simp only [Tree.W.reserved, List.mem_append]; exact .inl (.inl (.inl h))
omit [JHost] in
theorem has_bool (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (b : Bool) : Has M s σ (.id (if b then "true" else "false")) (.bool b) := by
  cases b
  · exact has_name hs hl (lits (by simp)) (by simp [global])
  · exact has_name hs hl (lits (by simp)) (by simp [global])
omit [JHost] in
theorem has_not {no x b} (h : Has M s σ x (.bool b)) : Has M s σ (orNot no x) (.bool (b != no)) := by
  cases no
  · simpa [orNot] using h
  · rw [Bool.bne_true]; exact fun σ' hm => ev_un (by simp) (h σ' hm) (by simp [unop])
omit [JHost] in
theorem pick {α} {f : α → String} {a b : α} (e : f a = f b) : ∀ {l : List α}, (l.map f).Nodup → a ∈ l → b ∈ l → a = b
  | [], _, h, _ => nomatch h
  | p :: l, hn, ha, hb => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with h | h <;> rcases List.mem_cons.1 hb with h' | h'
    · rw [h, h']
    · exact absurd (List.mem_map.2 ⟨b, h', by rw [← e, h]⟩) hn.1
    · exact absurd (List.mem_map.2 ⟨a, h, by rw [e, h']⟩) hn.1
    · exact pick e hn.2 h h'
omit [JHost] in
theorem ctor_inj (hW : W.ok = true) (hd : W.data t = some d) {k k'} (h : k ∈ d.ctors.map (·.1)) (h' : k' ∈ d.ctors.map (·.1)) (e : W.ctor d k = W.ctor d k') : k = k' := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h'
  rw [pick (f := fun p : String × List (String × Ty) => W.ctor d p.1) e (W.fine hW hd).variants ha hb]
omit [JHost] in
theorem plain_of (hW : W.ok = true) (hd : W.data t = some d) (h : d.shape ≠ .nul) : plain d := by
  have := (W.fine hW hd).shape
  refine ⟨fun e => h (this.2 (.inl e)), fun e => h (this.2 (.inr (.inl e))), fun e => h (this.2 (.inr (.inr (.inl e))))⟩

omit [JHost] in
theorem known_named {k y} (hk : c.known t d e = some (k, some y)) : ∃ p, (p, t, k, some y) ∈ c.facts := by
  simp only [Cx.known, Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
  obtain ⟨p, _, hk⟩ := hk
  split at hk
  · rename_i f hf
    have hm := List.mem_of_find?_eq_some hf
    have e := List.find?_some hf
    obtain ⟨q, t', k', y'⟩ := f
    cases hk; simp at e; obtain ⟨rfl, rfl⟩ := e
    exact ⟨_, hm⟩
  · split at hk <;> cases hk

/-! ## Fields -/

/-- `v`, or a pointer to it if it is a structure. -/
def Follows (W : Tree.W) (t : Ty) (w : J) (v : Val) : Prop :=
  Same W t w v ∨ ∃ v' d, v = .ptr v' ∧ Same W t w v' ∧ W.data t = some d ∧ (d.shape = .struct ∨ d.shape = .pair)
theorem operand_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (hw : DEv K ρ e w) (ht : ty c e = some t) :
    Gets M (operand r c sure e) s σ (Follows W t w) := by
  have easy : ∀ e', e' = e → Gets M (on r c sure e') s σ (Follows W t w) := by
    rintro _ rfl
    exact (on_does hr hs hl hw).imp fun v ⟨t', h1, h2⟩ => by rw [ht] at h1; cases h1; exact .inl h2
  unfold operand; split
  · rename_i o f
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, ht, Option.bind_some] at hc
      obtain ⟨h1, h2⟩ := hc
      obtain ⟨to, hto, h1⟩ := Option.bind_eq_some_iff.1 h1
      obtain ⟨do', hdo, h1⟩ := Option.map_eq_some_iff.1 h1
      cases hd : c.data t with
      | none => rw [hd] at h2; cases h2
      | some d =>
        rw [hd] at h2; simp at h2
        cases hw with | mem hw ho =>
        obtain ⟨⟨k1, fs1, hm, hf, _⟩, _⟩ := ty_mem hs.noOpt ht hto hdo
        rw [hs.data] at hdo hd
        refine (on_does hr hs hl hw).imp fun v ⟨t', h3, h4⟩ => ?_
        rw [hto] at h3; cases h3
        rcases same_opt hs.ok h4 hdo h1 with ⟨e, _⟩ | ⟨n, k, g, u, j, v', hc, e, rfl, h5⟩
        · cases e
        · cases e
          obtain ⟨n0, k0, _, _, hc'⟩ := (W.fine hs.ok hdo).opt h1
          rw [hc] at hc'; simp at hc'; obtain ⟨rfl, rfl, rfl, rfl⟩ := hc'
          rw [hc] at hm; simp at hm
          rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩; cases hf
          simp only [List.lookup] at hf ho
          split at hf <;> cases hf
          rename_i e; rw [e] at ho; cases ho
          exact .inr ⟨v', d, rfl, h5, hd, h2⟩
    · exact easy _ rfl
  · exact easy _ rfl
omit [JHost] in
/-- Go's field of a value is the field. -/
theorem follow (hW : W.ok = true) (h : Follows W t (.obj o) v) (hd : W.data t = some d) (h1 : d.kind ≠ .opt) (h2 : d.kind ≠ .chars) (h3 : d.shape ≠ .union)
    {f k fs} (hm : (k, fs) ∈ d.ctors) (hf : fs.lookup f = some u) (ho : o.lookup f = some w) : ∃ z, Model.field v (W.field f) = some z ∧ Same W u w z := by
  have F := W.fine hW hd
  by_cases hk : d.kind = .list
  · have hv : Same W t (.obj o) v := by
      rcases h with h | ⟨_, d', _, _, hd', h⟩; exact h
      rw [hd] at hd'; cases hd'; rw [F.shape.2 (.inr (.inl hk))] at h; simp at h
    rcases same_list hW hv hd hk with ⟨e, _⟩ | ⟨n, k', u', j, a, l, r, hc, e, rfl, ha, hr⟩
    · cases e
    cases e
    obtain ⟨n0, _, _, hc'⟩ := F.list hk
    rw [hc] at hc'; simp at hc'; obtain ⟨rfl, rfl, rfl⟩ := hc'
    rw [hc] at hm; simp at hm; rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩; cases hf
    simp only [List.lookup] at hf ho
    split at hf
    · rename_i e; rw [e] at ho; cases hf; cases ho; have e := eq_of_beq e; subst e
      exact ⟨a, by rw [(list_names hW).1]; simp [Model.cons, Model.field, List.lookup], ha⟩
    · rename_i e; rw [e] at ho; dsimp only at ho
      split at hf <;> cases hf
      rename_i e; rw [e] at ho; cases ho; have e := eq_of_beq e; subst e
      exact ⟨r, by rw [(list_names hW).2]; simp [Model.cons, Model.field, List.lookup], hr⟩
  by_cases hk' : d.kind = .map
  · have hv : Same W t (.obj o) v := by
      rcases h with h | ⟨_, d', _, _, hd', h⟩; exact h
      rw [hd] at hd'; cases hd'; rw [F.shape.2 (.inr (.inr (.inl hk')))] at h; simp at h
    rcases same_map hW hv hd hk' with ⟨e, _⟩ | ⟨n, k', fs', js, vs, hc, e, rfl, hj⟩
    · cases e
    cases e
    obtain ⟨_, _, _, _, hc'⟩ := F.map hk'
    rw [hc] at hc'; simp at hc'; obtain ⟨rfl, rfl, rfl⟩ := hc'
    rw [hc] at hm; simp at hm; rcases hm with ⟨_, rfl⟩ | ⟨rfl, rfl⟩; cases hf
    obtain ⟨n1, n2, _⟩ := F.names k fs (by simp [hc])
    obtain ⟨j, z, a1, a2, a3⟩ := field_get (g := W.field) hj n1 n2 hf
    rw [ho] at a1; cases a1; exact ⟨z, a2, a3⟩
  have hp : plain d := ⟨h1, hk, hk'⟩
  obtain ⟨v', hv', e'⟩ : ∃ v', Same W t (.obj o) v' ∧ (v = v' ∨ v = .ptr v') := by
    rcases h with h | ⟨v', _, e, h, _⟩; exact ⟨_, h, .inl rfl⟩; exact ⟨_, h, .inr e⟩
  have hb : t ≠ boolTy := by rintro rfl; obtain ⟨_, e, _⟩ := same_boolTy hW hv'; cases e
  rcases same_plain hW hv' hd hp h2 hb with ⟨_, _, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, e, _⟩ | ⟨k', fs', js, vs, _, hc, hj, e, rfl⟩ | ⟨_, _, _, _, e, _⟩
  · cases e
  · cases e
  · cases e; rw [hc] at hm; simp at hm; obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨n1, n2, _⟩ := F.names k fs (by simp [hc])
    obtain ⟨j, z, a1, a2, a3⟩ := field_get (g := W.field) hj n1 n2 hf
    rw [ho] at a1; cases a1
    refine ⟨z, ?_, a3⟩
    rcases e' with rfl | rfl <;> exact a2
  · exact absurd e h3
omit [JHost] in
theorem has_field {x f z} (h : Has M s σ x v) (hv : Model.field v f = some z) : Has M s σ (.mem x f) z := fun _ hm => ev_field (h _ hm) hv
theorem mem_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {f} (hu : ty c (.mem e f) = some u) (hw : DEv K ρ (.mem e f) w) :
    Gets M (exMem r c sure e f) s σ (Same W u w) := by
  cases hw with | mem he ho =>
  rename_i o
  unfold exMem
  refine .of fun t ht => .of fun d hd => ?_
  obtain ⟨k1, fs1, hm1, hf1, hk1⟩ := (ty_mem hs.noOpt hu ht hd).1
  rw [hs.data] at hd
  have F := W.fine hs.ok hd
  rw [hs.field]
  split
  · rename_i hk
    refine one_does (q := .un "*") hr hs hl he fun x v s₁ σ₁ _ _ hx sx => ?_
    rcases same_opt hs.ok sx hd hk with ⟨e, _⟩ | ⟨n, k, g, u', j, v', hc, e, rfl, h5⟩
    · cases e
    cases e
    obtain ⟨_, _, _, _, hc'⟩ := F.opt hk
    rw [hc] at hc'; simp at hc'; obtain ⟨rfl, rfl, rfl, rfl⟩ := hc'
    rw [hc] at hm1; simp at hm1
    rcases hm1 with ⟨_, rfl⟩ | ⟨_, rfl⟩; cases hf1
    simp only [List.lookup] at hf1 ho
    split at hf1 <;> cases hf1
    rename_i e; rw [e] at ho; cases ho
    exact ⟨v', fun _ hm => ev_un (by simp) (hx _ hm) (by simp [unop]), h5⟩
  · rename_i hk
    refine (operand_does hr hs hl he ht).bind fun x v s₁ σ₁ _ hx sx => ?_
    replace sx : Same W t (.obj o) v := by
      rcases sx with h | ⟨_, d', _, _, hd', h⟩; exact h
      rw [hd] at hd'; cases hd'; rw [F.shape.2 (.inr (.inr (.inr hk)))] at h; simp at h
    rcases same_chars hs.ok sx hd hk with ⟨e, _⟩ | ⟨n, k, l, cs, a, hc, e, rfl, ha, hr⟩
    · cases e
    cases e
    obtain ⟨_, _, hc'⟩ := F.chars hk
    rw [hc] at hc'; simp at hc'; obtain ⟨rfl, rfl⟩ := hc'
    rw [hc] at hm1; simp at hm1
    rcases hm1 with ⟨_, rfl⟩ | ⟨_, rfl⟩; cases hf1
    simp only [List.lookup] at hf1 ho
    split at hf1
    · rename_i e; rw [e] at ho; cases hf1; cases ho; have e := eq_of_beq e; subst e
      exact .pure (has_method hx .nil (by rw [(list_names hs.ok).1]; simp [method])) (.chr ha)
    · rename_i e; rw [e] at ho; dsimp only at ho
      split at hf1 <;> cases hf1
      rename_i e; rw [e] at ho; cases ho; have e := eq_of_beq e; subst e
      exact .pure (has_method hx .nil (by rw [(list_names hs.ok).2]; simp [method])) hr
  · rename_i hk1' hk2'
    split
    · rename_i hsh
      have hp : plain d := plain_of hs.ok hd (by rw [hsh]; nofun)
      -- the field of `z`, which holds the value
      have get : ∀ {k0 ns z x s₁ σ₁}, c.known t d e = some (k0, ns) → Same W t (.obj o) z → Has M s₁ σ₁ x z → Gets M (pure (.mem x (W.field f))) s₁ σ₁ (Same W u w) :=
        fun {k0 ns z x s₁ σ₁} hkn hz hx => by
        obtain ⟨k, fs, js, vs, h1, h2, e, rfl, hi⟩ := is_union hs.ok hz hd hp hsh
        cases e
        have hkk : k = k1 := by rw [hk1 _ _ hkn]; exact ((hi k0).1 (known_ok hs hd (.inr ⟨hp, hsh⟩) hz he hkn)).symm
        subst hkk
        rw [lookup_of_mem F.ctors hm1] at h1; cases h1
        obtain ⟨n1, n2, n3⟩ := F.names _ _ hm1
        obtain ⟨j, y, a1, a2, a3⟩ := field_get (g := W.field) h2 n1 n2 hf1
        have hne : (f == "tag") = false := by
          simp only [beq_eq_false_iff_ne]; rintro rfl; exact n3 (List.mem_map_of_mem (f := (·.1)) (lookup_mem hf1))
        simp only [List.lookup, hne] at ho
        rw [a1] at ho; cases ho
        exact .pure (has_field hx a2) a3
      split
      · rename_i k0 y hkn
        obtain ⟨z, h1, h2⟩ := named_ok hs hd he hkn
        refine get hkn h2 (has_state hs hl fun σ' _ hy => ev_var ?_ h2.held)
        obtain ⟨p, hp⟩ := known_named hkn
        rw [hy _ (hs.still _ _ _ _ hp).1, h1]
      · rename_i k0 hkn
        refine (operand_does hr hs hl he ht).bind fun x v s₁ σ₁ _ hx sx => ?_
        replace sx : Same W t (.obj o) v := by
          rcases sx with h | ⟨_, d', _, _, hd', h⟩; exact h
          rw [hd] at hd'; cases hd'; rw [hsh] at h; simp at h
        refine get hkn sx fun _ hm => ev_cast (hx _ hm) ?_
        obtain ⟨k, fs, js, vs, h1, h2, e, rfl, hi⟩ := is_union hs.ok sx hd hp hsh
        rw [(hi k0).1 (known_ok hs hd (.inr ⟨hp, hsh⟩) sx he hkn), hs.ctor]
        simp [isOf]
      · exact .none
    · rename_i hsh
      refine (operand_does hr hs hl he ht).bind fun x v s₁ σ₁ _ hx sx => ?_
      obtain ⟨z, h1, h2⟩ := follow hs.ok sx hd hk1' hk2' hsh hm1 hf1 ho
      exact .pure (has_field hx h1) h2

omit [JHost] in
theorem pair_field {vs : List Val} {i z} (h : vs[i]? = some z) (hi : i < 2) :
    field (.data "rt.Pair" (["A", "B"].zip vs)) (if i == 0 then "A" else "B") = some z := by
  match i, vs with
  | 0, [] | 1, [] | 1, [_] => simp at h
  | 0, a :: _ => simp at h; subst h; simp [Model.field]
  | 1, a :: b :: _ => simp at h; subst h; simp [Model.field, List.lookup]
  | i + 2, _ => omega
theorem idx_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {i} (hu : ty c (.idx e i) = some u) (hw : DEv K ρ (.idx e i) w) :
    Gets M (exIdx r c sure e i) s σ (Same W u w) := by
  cases hw with | idx he hi =>
  rename_i xs
  rw [ty.eq_def] at hu
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
  obtain ⟨t, ht, d, hd, hu⟩ := hu
  split at hu <;> try cases hu
  rename_i k fs hc
  simp only [Option.map_eq_some_iff, narrow_eq hs.noOpt] at hu
  obtain ⟨⟨f, _⟩, hf, rfl⟩ := hu
  rw [hs.data] at hd
  unfold exIdx
  refine (operand_does hr hs hl he ht).bind fun x v s₁ σ₁ _ hx sx => ?_
  obtain ⟨v', hv', e'⟩ : ∃ v', Same W t (.arr xs) v' ∧ (v = v' ∨ v = .ptr v') := by
    rcases sx with h | ⟨v', _, e, h, _⟩; exact ⟨_, h, .inl rfl⟩; exact ⟨_, h, .inr e⟩
  have F := W.fine hs.ok hd
  cases hv' with
  | arr => cases hd
  | pair hd' hp hsh hc' hj =>
    rw [hd] at hd'; cases hd'
    obtain ⟨_, a, b, hc''⟩ := F.pair hp hsh
    rw [hc] at hc' hc''; cases hc'; cases hc''
    obtain ⟨_, z, h1, h2, h3⟩ := sameL_get hj (i := i) (by simp only [List.getElem?_map, hf]; rfl)
    rw [hi] at h1; cases h1
    refine .pure (has_field hx (z := z) ?_) h3
    have := pair_field h2 (by have := (List.getElem?_eq_some_iff.1 hf).1; simpa using this)
    rcases e' with rfl | rfl <;> exact this

/-! ## Which constructor -/

theorem tag_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {k no b} (hw : DEv K ρ (.eqs (.mem e "tag") k) (.bool b)) :
    Gets M (exTag r c sure e k no) s σ (· = .bool (b != no)) := by
  generalize hj : J.bool b = j at hw
  cases hw with | eqs hw => cases hw with | mem he ho =>
  cases hj
  unfold exTag
  refine .of fun t ht => .of fun d hd => ?_
  have hd' := hd; rw [hs.data] at hd
  split; · exact .none
  rename_i hg
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Option.isNone_iff_eq_none] at hg
  obtain ⟨hsh, hk⟩ := hg
  obtain ⟨fs, hk⟩ := Option.ne_none_iff_exists'.1 hk
  have hk := List.mem_map_of_mem (f := (·.1)) (lookup_mem hk)
  have hp : plain d := plain_of hs.ok hd (by rw [hsh]; nofun)
  split
  · rename_i k0 ns hkn
    refine one_does (q := fun _ => orNot no (.id (if k0 == k then "true" else "false"))) hr hs hl he fun x v s₁ σ₁ hs₁ hl₁ _ sx => ?_
    have hi := known_ok hs hd (.inr ⟨hp, hsh⟩) sx he hkn
    obtain ⟨k', fs', js, vs, _, _, e, _, h3⟩ := is_union hs.ok sx hd hp hsh
    cases e; simp [List.lookup] at ho; subst ho
    rw [← (h3 k0).1 hi]
    exact ⟨_, has_not (has_bool hs₁ hl₁ (k0 == k)), by rw [Bool.beq_eq_decide_eq]⟩
  · refine one_does (q := fun x => orNot no (.isA x [c.ctor d k] none)) hr hs hl he fun x v s₁ σ₁ _ _ hx sx => ?_
    obtain ⟨k', fs', js, vs, h1, h2, e, rfl, hi⟩ := is_union hs.ok sx hd hp hsh
    cases e; simp [List.lookup] at ho; subst ho
    refine ⟨_, has_not fun _ hm => ev_is (hx _ hm) ?_, rfl⟩
    have h1 := List.mem_map_of_mem (f := (·.1)) (lookup_mem h1)
    rw [hs.ctor]
    simp only [isOf, List.contains_cons, List.contains_nil, Bool.or_false, Option.some.injEq]
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun e => ctor_inj hs.ok hd h1 hk e, fun e => by rw [e]⟩

omit [JHost] in
theorem ctor_name (hW : W.ok = true) (hd : W.data t = some d) (hs : d.shape = .enum) {k} (hk : k ∈ d.ctors.map (·.1)) :
    W.ctor d k ∈ W.reserved ∧ global (W.ctor d k) = some (.data (W.ctor d k) []) := by
  constructor
  · unfold Tree.W.data at hd; split at hd <;> try cases hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
    simp only [Tree.W.reserved, List.mem_append, List.mem_flatMap]
    exact .inr ⟨_, Table.mem hd, by simp only [hs, beq_self_eq_true, ite_true]; exact List.mem_map_of_mem (f := (W.ctor d ·.1)) ha⟩
  · have := (W.fine hW hd).own (plain_of hW hd (by rw [hs]; nofun)) (.inl hs) k hk
    simp [isOwn] at this
    simp [global, this]
omit [JHost] in
theorem str_does (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {k} : Gets M (exStr c t k) s σ (Same W t (.str k)) := by
  unfold exStr; split
  · exact .pure (fun _ _ => ev_str) .str
  · refine .of fun d hd => ?_
    rw [hs.data] at hd
    split
    · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨fs, h2⟩ := Option.isSome_iff_exists.1 h.2
      have hk := List.mem_map_of_mem (f := (·.1)) (lookup_mem h2)
      obtain ⟨h3, h4⟩ := ctor_name hs.ok hd h.1 hk
      rw [hs.ctor]
      exact .pure (has_name hs hl h3 h4) (.enum hd (plain_of hs.ok hd (by rw [h.1]; nofun)) h.1 hk)
    · exact .none
omit [JHost] in
theorem strs_eq (hW : W.ok = true) {a b : String} {v v'} (h : Same W t (.str a) v) (h' : Same W t (.str b) v') (no : Bool) :
    binop (if no then "!=" else "==") v v' = some (.bool (decide (a = b) != no)) := by
  generalize hj : J.str a = j at h
  generalize hj' : J.str b = j' at h'
  cases h with
  | str => cases h' with
    | str => cases hj; cases hj'; cases no <;> simp [binop, like, plainEq]
    | enum hd => cases hd
    | _ => cases hj'
  | enum hd _ _ h1 => cases h' with
    | str => cases hd
    | enum hd' _ _ h2 =>
      rw [hd] at hd'; cases hd'; cases hj; cases hj'
      have : decide (W.ctor _ a = W.ctor _ b) = decide (a = b) := decide_eq_decide.2 ⟨ctor_inj hW hd h1 h2, fun e => by rw [e]⟩
      cases no <;> simp only [binop, like, Option.bind_eq_bind, Option.bind_some, this] <;> simp [plainEq]
    | _ => cases hj'
  | _ => cases hj
theorem is_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {k no b} (hw : DEv K ρ (.eqs e k) (.bool b)) :
    Gets M (exIs r c sure e k no) s σ (· = .bool (b != no)) := by
  generalize hj : J.bool b = j at hw
  cases hw with | eqs he =>
  cases hj
  unfold exIs
  refine .of fun t ht => (hr _ _ _ _ _ _ _ _ hs hl he).bind fun x v s₁ σ₁ h1 hx sx => ?_
  obtain ⟨hs₁, hl₁⟩ := hs.step hl h1
  refine (str_does hs₁ hl₁).bind fun y v' s₂ σ₂ h2 hy sy => ?_
  exact .pure (has_bin (by cases no <;> simp) (hx.step h2) hy (strs_eq hs.ok sx sy no)) rfl

/-! ## `nil` -/

theorem null_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {no} (he : DEv K ρ e w) :
    Gets M (exNull r c sure e no) s σ (· = .bool (w.isNull != no)) := by
  unfold exNull
  refine .of fun t ht => .of fun d hd => ?_
  rw [hs.data] at hd
  have F := W.fine hs.ok hd
  split
  · rename_i hk; have hk := eq_of_beq hk
    refine (operand_does hr hs hl he ht).bind fun x v s₁ σ₁ _ hx sx => ?_
    replace sx : Same W t w v := by
      rcases sx with h | ⟨_, d', _, _, hd', h⟩; exact h
      rw [hd] at hd'; cases hd'; rw [F.shape.2 (.inr (.inr (.inr hk)))] at h; simp at h
    refine .pure (has_not (b := w.isNull) (has_method hx .nil ?_)) rfl
    rcases same_chars hs.ok sx hd hk with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl, _⟩ <;> simp [method, J.isNull]
  · rename_i hk
    split
    · rename_i hsh; have hsh := eq_of_beq hsh
      refine one_does (q := fun x => .bin (if no then "!=" else "==") x (.id "nil")) hr hs hl he fun x v s₁ σ₁ hs₁ hl₁ hx sx => ?_
      refine ⟨_, has_bin (by cases no <;> simp) hx (has_name hs₁ hl₁ (lits (by simp)) (v := .nil) (by simp [global])) ?_, rfl⟩
      have : (w = .null ∧ v = .nil) ∨ w.isNull = false ∧ ∃ v', v = .ptr v' := by
        rcases F.shape.1 hsh with h | h | h | h
        · rcases same_opt hs.ok sx hd h with h | ⟨_, _, _, _, _, _, _, rfl, rfl, _⟩; exact .inl h; exact .inr ⟨rfl, _, rfl⟩
        · rcases same_list hs.ok sx hd h with h | ⟨_, _, _, _, _, _, _, _, rfl, rfl, _⟩; exact .inl h; exact .inr ⟨rfl, _, rfl⟩
        · rcases same_map hs.ok sx hd h with h | ⟨_, _, _, _, _, _, rfl, rfl, _⟩; exact .inl h; exact .inr ⟨rfl, _, rfl⟩
        · rw [h] at hk; exact absurd rfl hk
      rcases this with ⟨rfl, rfl⟩ | ⟨h, v', rfl⟩
      · cases no <;> simp [binop, like, plainEq, J.isNull]
      · rw [h]; cases no <;> simp [binop, like, plainEq]
    · exact .none

/-! ## Numbers -/

/-- `v` is the number `n` as a comparison has it. `lit`: it may be a literal. -/
inductive Side (l : Bool) (n : Nat) : Bool → Ty → Val → Prop where
  | chr : Side l n false .char (.chr n)
  | u {k : Nat} : Side l n false (.u k) (.u k n)
  | lit {k : Nat} : l = true → n < 2 ^ k → Side l n false (.u k) (.lit n)
  | wide {t : Ty} : Side l n true t (.u 64 n)
  | wideL {t : Ty} : l = true → n < 2 ^ 64 → Side l n true t (.lit n)
omit [JHost] in
theorem like_u' {k n m : Nat} (h : n < 2 ^ k) : like (.u k m) (.lit n) = some (.u k n) := like_u h
omit [JHost] in
theorem like_same {k n m : Nat} : like (.u k m) (.u k n) = some (.u k n) := rfl
omit [JHost] in
theorem like_lit {k n m : Nat} : like (.lit m) (.u k n) = some (.u k n) := rfl
omit [JHost] in
theorem side_bin {l l' m n wide t v v'} (o : Cmp) (no : Bool) (hl : l = false ∨ l' = false) (h : Side l m wide t v) (h' : Side l' n wide t v') :
    binop (sign o no) v v' = some (.bool (o.run m n != no)) := by
  have u : ∀ k, binop (sign o no) (.u k m) (.u k n) = some (.bool (o.run m n != no)) := by
    intro k
    cases o <;> cases no <;> simp [binop, like, sign, Model.compare, plainEq, Cmp.run] <;> (try rw [Bool.eq_iff_iff]; simp; omega)
  have l1 : ∀ k, m < 2 ^ k → binop (sign o no) (.lit m) (.u k n) = some (.bool (o.run m n != no)) := fun k h => by
    rw [← u k]; unfold binop; rw [like_u' h]; rfl
  have l2 : ∀ k, n < 2 ^ k → binop (sign o no) (.u k m) (.lit n) = some (.bool (o.run m n != no)) := fun k h => by
    rw [← u k]; unfold binop; rw [like_u' h]; rfl
  cases h with
  | chr => cases h' with
    | chr => cases o <;> cases no <;> simp [binop, like, sign, Model.compare, plainEq, Cmp.run] <;> (try rw [Bool.eq_iff_iff]; simp; omega)
  | u => cases h' with
    | u => exact u _
    | lit _ h => exact l2 _ h
  | lit e h => cases h' with
    | u => exact l1 _ h
    | lit e' _ => rcases hl with h | h <;> simp_all
  | wide => cases h' with
    | wide => exact u _
    | wideL _ h => exact l2 _ h
  | wideL e h => cases h' with
    | wide => exact l1 _ h
    | wideL e' _ => rcases hl with h | h <;> simp_all
omit [JHost] in
theorem same_num {n : Nat} (h : Same W t (.num n) v) : (t = .char ∧ n.isValidChar ∧ v = .chr n) ∨ ∃ k, t = .u k ∧ n < 2 ^ k ∧ v = .u k n := by
  cases h with
  | chr h => exact .inl ⟨rfl, h, rfl⟩
  | u h => exact .inr ⟨_, rfl, h, rfl⟩
theorem rune_does (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (hM : World W K M) {n : Nat} (h : n < 2 ^ 31) : Has M s σ (runeOf n) (.chr n) := by
  unfold runeOf; split
  · exact fun _ _ => ev_chr
  · refine has_conv hs hl hM (by simp) (fun _ _ => ev_int) ?_
    show (if "rune" = "rune" then like (.chr 0) (.lit n) else none) = _
    rw [ite_eq_left rfl]
    exact ite_eq_left (show (0 : Int) ≤ n ∧ (n : Int) < 2 ^ 31 from ⟨by omega, by exact_mod_cast h⟩)
theorem num_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {wide} {n : Nat} (he : DEv K ρ e (.num n))
    (hf : wide = false → fits c t e = true) : Gets M (exNum r c sure t wide e) s σ (Side (isNum e) n wide t) := by
  unfold exNum; split
  · cases he
    split
    · rename_i hw; subst hw
      split
      · rename_i h; exact .pure (fun _ _ => ev_int) (.wideL rfl h)
      · exact .none
    · rename_i hw; simp at hw; subst hw
      have hf := hf rfl
      unfold fits at hf; dsimp only at hf
      split at hf
      · simp at hf; exact .pure (fun _ _ => ev_int) (.lit rfl hf)
      · simp at hf; exact .pure (rune_does hs hl hM hf) .chr
      · cases hf
  · refine (hr _ _ _ _ _ _ _ _ hs hl he).bind fun x v s₁ σ₁ h1 hx sx => ?_
    obtain ⟨hs₁, hl₁⟩ := hs.step hl h1
    split
    · rename_i hw; simp only [Bool.and_eq_true] at hw; obtain ⟨rfl, _⟩ := hw
      split
      · rename_i hg
        have h64 : n < 2 ^ 64 := by
          rcases same_num sx with ⟨_, hv, _⟩ | ⟨k, rfl, hk, rfl⟩
          · unfold Nat.isValidChar at hv; omega
          · simp [narrow] at hg; exact Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) hg)
        have := conv_does (k := 64) hs₁ hl₁ hM (by decide) (n := n) (by
          rcases same_num sx with ⟨_, _, rfl⟩ | ⟨k, _, _, rfl⟩; exact .inl rfl; exact .inr ⟨_, rfl⟩) hx
        rw [Nat.mod_eq_of_lt h64] at this
        exact .pure this .wide
      · exact .none
    · rename_i hw
      refine .pure hx ?_
      cases wide
      · rcases same_num sx with ⟨rfl, hv, rfl⟩ | ⟨k, rfl, hk, rfl⟩; exact .chr; exact .u
      · simp at hw; subst hw
        obtain ⟨_, _, e, rfl⟩ := same_u sx; cases e; exact .wide
theorem cmp_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {o no a b b'} (hw : DEv K ρ (.ncmp o a b) (.bool b')) :
    Gets M (exCmp r c sure o no a b) s σ (· = .bool (b' != no)) := by
  generalize hj : J.bool b' = j at hw
  cases hw with | ncmp ha hb =>
  rename_i m n
  cases hj
  have hsign : sign o no ≠ "&&" ∧ sign o no ≠ "||" := by cases o <;> cases no <;> simp [sign]
  unfold exCmp; split
  · cases ha; cases hb
    split
    · rename_i h
      have h1 : Has M s σ (conv "uint64" (.int m)) (.u 64 m) :=
        has_conv hs hl hM (by simp) (fun _ _ => ev_int) (by simp only [convert, show width "uint64" = some 64 by decide]; exact like_u h.1)
      exact .pure (has_bin hsign h1 (fun _ _ => ev_int) (side_bin (l := false) (l' := true) (t := .nat) o no (.inl rfl) .wide (.wideL rfl h.2))) rfl
    · exact .none
  · rename_i hnn
    have hnn : isNum a = false ∨ isNum b = false := by
      cases a <;> cases b <;> first | exact .inl rfl | exact .inr rfl | exact absurd rfl (hnn _ _ _ _ rfl)
    refine .of fun t ht => ?_
    dsimp only
    generalize hw : (!(fits c t a && fits c t b)) = wide
    have hf : wide = false → fits c t a = true ∧ fits c t b = true := by rintro rfl; simpa using hw
    have htb : wide = false → (if isNum a || isNum b then t else (ty c b).getD t) = t := fun h => by
      split
      · rfl
      · rename_i hi; simp at hi
        have := (hf h).2
        have : ty c b = some t := by cases b <;> first | (cases hi.2; done) | simpa [fits] using this
        rw [this]; rfl
    refine (num_does hM hr hs hl ha fun h => (hf h).1).bind fun x v s₁ σ₁ h1 hx sx => ?_
    obtain ⟨hs₁, hl₁⟩ := hs.step hl h1
    refine (num_does hM hr hs₁ hl₁ hb fun h => by rw [htb h]; exact (hf h).2).bind fun y v' s₂ σ₂ h2 hy sy => ?_
    refine .pure (has_bin hsign (hx.step h2) hy (side_bin o no hnn sx ?_)) rfl
    cases wide
    · rw [htb rfl] at sy; exact sy
    · cases sy with | wide => exact .wide | wideL h h' => exact .wideL h h'

end Leanto.Backend.Go.Tree
