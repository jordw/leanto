import Leanto.Backend.Rust.RustData
/-!
# What is known where an expression is

`State`: the variables of the proved tree and of Rust hold the same values, and what a `Cx` says of the constructors of values is
so. `norm` keeps what an expression means, and `learn` what is known.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Read Model

attribute [local instance] rustLang

/-! ## Paths -/

def part (f : String) : J → Option J
  | .obj o => o.lookup f | .arr xs => f.toNat?.bind (xs[·]?) | _ => none
/-- The value at a path of `key`. -/
def look (ρ : JEnv) : List String → Option J
  | [] => none | [x] => ρ.lookup x | f :: p => (look ρ p).bind (part f)
theorem look_cons {ρ f p} (h : p ≠ []) : look ρ (f :: p) = (look ρ p).bind (part f) := by
  cases p with | nil => exact absurd rfl h | cons => rfl
theorem to_nat (i : Nat) : (toString i).toNat? = some i := Nat.toNat?_repr i
theorem decimal_repr (n : Nat) : decimal (Nat.repr n).toList = some n := by
  have e : (Nat.repr n).toList = Nat.toDigits 10 n := by simp [Nat.repr]
  have h0 : Nat.toDigits 10 n ≠ [] := by simp
  rw [e, decimal, if_pos ⟨h0, List.all_eq_true.2 fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc⟩, Nat.ofDigitChars_ten_toDigits]
theorem signed_repr (i : Int) : signed (toString i).toList = some i := by
  cases i with
  | ofNat n =>
    rw [show toString (Int.ofNat n) = Nat.repr n from rfl]
    have h := decimal_repr n
    unfold signed; split
    · rename_i ds e; rw [e, decimal] at h; split at h
      · rename_i h'; simp at h'
      · cases h
    · rw [h]; rfl
  | negSucc n =>
    rw [show toString (Int.negSucc n) = "-" ++ Nat.repr (n + 1) from rfl, String.toList_append, show "-".toList = ['-'] by simp, List.singleton_append]
    simp only [signed, decimal_repr]; rfl
theorem key_look [JHost] {K : Calls} {ρ : JEnv} : ∀ {e : JE} {w p}, DEv K ρ e w → key e = some p → p ≠ [] ∧ look ρ p = some w
  | .var x, _, _, h, e => by cases h with | var h => cases e; exact ⟨nofun, h⟩
  | .mem e f, _, _, h, k => by
    cases h with | mem h hf =>
    simp only [key, Option.map_eq_some_iff] at k
    obtain ⟨q, k, rfl⟩ := k
    obtain ⟨hn, hq⟩ := key_look h k
    exact ⟨nofun, by rw [look_cons hn, hq]; exact hf⟩
  | .idx e i, _, _, h, k => by
    cases h with | idx h hf =>
    simp only [key, Option.map_eq_some_iff] at k
    obtain ⟨q, k, rfl⟩ := k
    obtain ⟨hn, hq⟩ := key_look h k
    exact ⟨nofun, by rw [look_cons hn, hq]; simp only [Option.bind_some, part, to_nat]; exact hf⟩
theorem look_set {ρ : JEnv} {x w} : ∀ {p : List String}, p.getLast? ≠ some x → look (ρ.set x w) p = look ρ p
  | [], _ => rfl
  | [y], h => by
    simp at h
    show (ρ.set x w).lookup y = ρ.lookup y
    induction ρ with
    | nil => rfl
    | cons q ρ ih =>
      obtain ⟨z, v⟩ := q
      unfold JEnv.set; split
      · rename_i e; subst e; simp only [List.lookup, beq_eq_false_iff_ne.2 h]
      · simp only [List.lookup, ih]
  | f :: g :: p, h => by
    rw [look_cons (p := g :: p) (by simp), look_cons (p := g :: p) (by simp), look_set (p := g :: p) (by rwa [List.getLast?_cons_cons] at h)]
theorem look_new {ρ : JEnv} {x w} : ∀ {p : List String}, p.getLast? ≠ some x → look ((x, w) :: ρ) p = look ρ p
  | [], _ => rfl
  | [y], h => by
    simp at h
    show List.lookup y ((x, w) :: ρ) = ρ.lookup y
    simp only [List.lookup, beq_eq_false_iff_ne.2 h]
  | f :: g :: p, h => by
    rw [look_cons (p := g :: p) (by simp), look_cons (p := g :: p) (by simp), look_new (p := g :: p) (by rwa [List.getLast?_cons_cons] at h)]

/-! ## The state -/

/-- What `ns` names are the fields of `w`, which constructor `k` made. -/
def Named (W : W) (d : Data) (σ : Model.Env) (k : String) (w : J) (ns : List (String × String)) : Prop :=
  ∀ fs, d.ctors.lookup k = some fs → ∀ f y, ns.lookup f = some y → ∃ u j v, fs.lookup f = some u ∧ part f w = some j ∧ σ.lookup y = some v ∧ Same W u j v

structure State (W : W) (c : Cx) (ρ : JEnv) (σ : Model.Env) : Prop where
  w : c.w = W
  ok : W.ok = true
  free : ∀ l x, c.free l x ∉ l
  reserved : ∀ y ∈ W.reserved, y ∈ c.taken ∧ σ.lookup y = none
  bound : ∀ x y t, c.vars.lookup x = some (y, t) → (σ.lookup y).isSome
  used : ∀ x y t, c.vars.lookup x = some (y, t) → y ∈ c.taken
  /-- No variable of the proved tree hides another, and each is declared in Rust or will be. -/
  once : (ρ.map (·.1)).Nodup
  only : ∀ x ∈ ρ.map (·.1), c.has x = true
  apart : ∀ x x' y t t', c.vars.lookup x = some (y, t) → c.vars.lookup x' = some (y, t') → x = x'
  /-- The variables of the proved tree and of Rust hold the same values. -/
  vars : ∀ x y t w, c.vars.lookup x = some (y, t) → c.unset.contains x = false → ρ.lookup x = some w → ∃ v, σ.lookup y = some v ∧ Same W t w v
  facts : ∀ p t k ns, (p, t, k, ns) ∈ c.facts → ∀ w v d, look ρ p = some w → W.data t = some d → Same W t w v →
    Is d k w
  named : ∀ p t k ns, (p, t, k, some ns) ∈ c.facts → ∀ w d, look ρ p = some w → W.data t = some d → Named W d σ k w ns
  /-- (No name that a pattern gave is a variable's, so none changes.) -/
  still : ∀ p t k ns, (p, t, k, some ns) ∈ c.facts → ∀ f y, (f, y) ∈ ns → y ∈ c.taken ∧ ∀ x t', c.vars.lookup x ≠ some (y, t')
  nots : ∀ p t k, (p, t, k) ∈ c.nots → ∀ w v d, look ρ p = some w → W.data t = some d → Same W t w v → ¬ Is d k w

theorem null_iff {w : J} : w.isNull = true ↔ w = .null := by cases w <;> simp [J.isNull]
/-- `e`, a test whether constructor `s` made `e0`, gives `b`. -/
inductive Tests [JHost] (K : Calls) (c : Cx) (ρ : JEnv) (e0 : JE) (s : String) : Bool → Prop where
  | tag {b} : DEv K ρ (.eqs (.mem e0 "tag") s) (.bool b) → Tests K c ρ e0 s b
  | opt {t d w} : ty c e0 = some t → c.data t = some d → d.kind = .opt → d.ctors.head?.map (·.1) = some s → DEv K ρ e0 w → Tests K c ρ e0 s w.isNull
/-- `e` gives `w`; of an option a test of its constructor does too, which only this tree has. -/
def Means [JHost] (K : Calls) (c : Cx) (ρ : JEnv) (e : JE) (w : J) : Prop :=
  DEv K ρ e w ∨ (∃ e0 s b, e = .eqs (.mem e0 "tag") s ∧ Tests K c ρ e0 s b ∧ w = .bool b) ∨
    ∃ e0 s b, e = .not (.eqs (.mem e0 "tag") s) ∧ Tests K c ρ e0 s b ∧ w = .bool !b

variable [JHost] {W : W} {K : Calls} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {d : Data} {e : JE} {w : J} {v : Val}

theorem State.data (hs : State W c ρ σ) (t : Ty) : c.data t = W.data t := by rw [← hs.w]; cases t <;> rfl

/-- What is known of a value's constructor is so. -/
theorem known_ok (hs : State W c ρ σ) (hd : W.data t = some d) (ht : tagged d) (h : Same W t w v) (he : DEv K ρ e w) {k ns}
    (hk : c.known t d e = some (k, ns)) : Is d k w := by
  simp only [Cx.known, Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
  obtain ⟨p, hp, hk⟩ := hk
  have hl := (key_look he hp).2
  split at hk
  · rename_i f hf
    split at hk
    case isFalse => cases hk
    rename_i e
    have hm := List.mem_of_find?_eq_some hf
    have e' := List.find?_some hf
    obtain ⟨q, t', k', ns'⟩ := f
    cases hk
    simp at e' e; subst e' e
    exact hs.facts _ _ _ _ hm _ _ _ hl hd h
  · split at hk <;> cases hk
    rename_i hf
    obtain ⟨k', hk', hi, _⟩ := is_one hs.ok h hd ht
    obtain ⟨⟨k', fs⟩, hm, rfl⟩ := List.mem_map.1 hk'
    have : (k', fs) ∈ d.ctors.filter fun (n, _) => !c.nots.any fun f => decide (f = (p, t, n)) := by
      refine List.mem_filter.2 ⟨hm, ?_⟩
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      rintro f hf rfl
      exact hs.nots _ _ _ hf _ _ _ hl hd h hi
    rw [hf] at this
    simp only [List.mem_singleton, Prod.mk.injEq] at this
    exact this.1 ▸ hi

/-- What a name is that a pattern gave a field. -/
theorem named_ok (hs : State W c ρ σ) (hd : W.data t = some d) (he : DEv K ρ e w) {k ns} (hk : c.known t d e = some (k, some ns)) : Named W d σ k w ns := by
  simp only [Cx.known, Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
  obtain ⟨p, hp, hk⟩ := hk
  have hl := (key_look he hp).2
  split at hk
  · rename_i f hf
    split at hk
    case isFalse => cases hk
    rename_i e
    have hm := List.mem_of_find?_eq_some hf
    have e' := List.find?_some hf
    obtain ⟨q, t', k', ns'⟩ := f
    cases hk
    simp at e' e; subst e' e
    exact hs.named _ _ _ _ hm _ _ hl hd
  · split at hk <;> cases hk

/-! ## Tests of constructors -/

/-- What has a tag is of a type that has them. -/
theorem tag_tagged (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) {o s} (hw : w = .obj o) (ho : o.lookup "tag" = some s) :
    plain d ∧ d.shape = .union := by
  have F := W.fine hW hd
  by_cases hk : d.kind = .opt
  · exfalso
    rcases same_opt hW h hd hk with ⟨rfl, _⟩ | ⟨n, k, f, u, _, _, hc, rfl, _⟩
    · cases hw
    · cases hw
      have := (F.names k [(f, u)] (by simp [hc])).2.2
      simp only [List.lookup] at ho; split at ho
      · rename_i e; have e := eq_of_beq e; subst e; simp at this
      · cases ho
  by_cases hk' : d.kind = .list
  · exfalso
    rcases same_list hW h hd hk' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, rfl, _⟩
    · cases hw
    · cases hw; simp [List.lookup] at ho
  by_cases hk'' : d.kind = .map
  · exfalso
    rcases same_map hW h hd hk'' with ⟨rfl, _⟩ | ⟨n, k, fs, _, _, hc, rfl, _⟩
    · cases hw
    · cases hw; rw [zip_none (F.names k fs (by simp [hc])).2.2] at ho; cases ho
  have hp : plain d := ⟨hk, hk', hk''⟩
  refine ⟨hp, ?_⟩
  by_cases hb : t = boolTy
  · subst hb; obtain ⟨b, rfl, _⟩ := same_boolTy hW h; cases hw
  rcases same_plain h hd hp hb with ⟨_, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨k, fs, _, _, _, hc, _, rfl, _⟩ | ⟨_, _, _, _, e, _⟩
  · cases hw
  · cases hw
  · cases hw; rw [zip_none (F.names k fs (by simp [hc])).2.2] at ho; cases ho
  · exact e
theorem tests_ok (hs : State W c ρ σ) {e0 s b} (h : Tests K c ρ e0 s b) :
    ∃ w, DEv K ρ e0 w ∧ ∀ t v d, W.data t = some d → Same W t w v → (∀ t', ty c e0 = some t' → t' = t) → tagged d ∧ (b = true ↔ Is d s w) := by
  cases h with
  | tag h =>
    generalize hj : J.bool b = j at h
    cases h with | eqs h => cases h with | mem h ho =>
    cases hj
    refine ⟨_, h, fun t v d hd hv _ => ?_⟩
    have hu := tag_tagged hs.ok hv hd rfl ho
    refine ⟨.inr hu, ?_⟩
    rw [Is, ite_eq_right hu.1.1, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨_, rfl, ho⟩
    · rintro ⟨_, e, h⟩; cases e; rw [ho] at h; cases h; rfl
  | opt h1 h2 h3 h4 h5 =>
    refine ⟨_, h5, fun t v d hd hv ht => ?_⟩
    have := ht _ h1; subst this
    rw [hs.data, hd] at h2; cases h2
    refine ⟨.inl h3, ?_⟩
    rw [Is, ite_eq_left h3, h4]; simp only [iff_true, null_iff]

/-! ## What `norm` keeps -/

theorem means_not {e b} (h : Means K c ρ e (.bool b)) (hn : ∀ e', e ≠ .not e') : Means K c ρ (.not e) (.bool !b) := by
  rcases h with h | ⟨e0, s, b', rfl, h, e⟩ | ⟨_, _, _, e, _⟩
  · exact .inl (.not h)
  · cases e; exact .inr (.inr ⟨_, _, _, rfl, h, rfl⟩)
  · exact absurd e (hn _)
theorem means_bool {b w} (h : Means K c ρ (.bool b) w) : w = .bool b := by
  rcases h with h | ⟨_, _, _, e, _⟩ | ⟨_, _, _, e, _⟩
  · cases h; rfl
  · cases e
  · cases e
theorem norm_means : ∀ {e : JE} {w}, DEv K ρ e w → Means K c ρ (norm c e) w
  | .isNull e, w, h => by
    rw [norm.eq_def]; dsimp only; split
    · split
      · rename_i d _ hd _ _ _ _ _ hk hc
        cases h with | isNull h =>
        have hd := Option.bind_eq_some_iff.1 hd
        obtain ⟨t, ht, hd⟩ := hd
        exact .inr (.inl ⟨_, _, _, rfl, .opt ht hd hk (by simp [hc]) h, rfl⟩)
      · exact .inl h
    · exact .inl h
  | .ncmp o a b, w, h => by
    rw [norm.eq_def]; split <;> try (rename_i e; cases e; done)
    · rename_i e; cases e
      cases h with | ncmp h1 h2 => cases h1; cases h2; exact .inl .bool
    · exact .inl h
  | .not e, w, h => by
    cases h with | not h =>
    have ih : Means K c ρ (norm c e) _ := norm_means h
    rw [norm.eq_def]; dsimp only
    generalize norm c e = e' at ih
    split
    · rcases ih with ih | ⟨_, _, _, e, _⟩ | ⟨_, _, _, e, _⟩
      · cases ih; exact .inl .bool
      · cases e
      · cases e
    · rcases ih with ih | ⟨_, _, _, e, _⟩ | ⟨_, _, _, e, ht, e'⟩
      · cases ih with | not ih => simpa using .inl ih
      · cases e
      · cases e; cases e'; simpa using .inr (.inl ⟨_, _, _, rfl, ht, rfl⟩)
    · rename_i hn; exact means_not ih (fun e' h => hn _ h)
  | .and a b, w, h => by
    have ha : ∀ {w}, DEv K ρ a w → Means K c ρ (norm c a) w := norm_means
    have hb : ∀ {w}, DEv K ρ b w → Means K c ρ (norm c b) w := norm_means
    rw [norm.eq_def]; dsimp only
    generalize norm c a = a' at ha
    generalize norm c b = b' at hb
    split
    · cases h with
      | andF h => have := means_bool (ha h); cases this
      | andT _ h => exact .inl h
    · cases h with
      | andF h => exact .inl h
      | andT h h' => cases means_bool (hb h'); exact .inl h
    · cases h with
      | andF h => exact .inl .bool
      | andT h _ => cases means_bool (ha h)
    · exact .inl h
  | .or a b, w, h => by
    have ha : ∀ {w}, DEv K ρ a w → Means K c ρ (norm c a) w := norm_means
    have hb : ∀ {w}, DEv K ρ b w → Means K c ρ (norm c b) w := norm_means
    rw [norm.eq_def]; dsimp only
    generalize norm c a = a' at ha
    generalize norm c b = b' at hb
    split
    · cases h with
      | orT h => have := means_bool (ha h); cases this
      | orF _ h => exact .inl h
    · cases h with
      | orT h => exact .inl h
      | orF h h' => cases means_bool (hb h'); exact .inl h
    · cases h with
      | orT h => exact .inl .bool
      | orF h _ => cases means_bool (ha h)
    · exact .inl h
  | .var _, _, h | .big .., _, h | .num .., _, h | .str _, _, h | .bool _, _, h | .null, _, h | .obj .., _, h | .arr _, _, h | .spread .., _, h
  | .mem .., _, h | .idx .., _, h | .eqs .., _, h | .cond .., _, h | .call .., _, h | .prim .., _, h | .host .., _, h => .inl h

/-! ## What is learnt -/

theorem says_ok : ∀ {e : JE} {b}, DEv K ρ e (.bool b) → (∀ p ∈ (says b e).1, Tests K c ρ p.1 p.2 true) ∧ ∀ p ∈ (says b e).2, Tests K c ρ p.1 p.2 false
  | .not e, b, h => by
    generalize hj : J.bool b = j at h
    cases h with | not h => cases hj; simpa only [says, Bool.not_not] using says_ok h
  | .and x y, b, h => by
    cases b
    · simp [says]
    · cases h with | andT h1 h2 =>
      have h1 := says_ok h1; have h2 := says_ok h2
      simp only [says, ite_true, List.mem_append]
      exact ⟨fun p hp => hp.elim (h1.1 p) (h2.1 p), fun p hp => hp.elim (h1.2 p) (h2.2 p)⟩
  | .or x y, b, h => by
    cases b
    · cases h with | orF h1 h2 =>
      have h1 := says_ok h1; have h2 := says_ok h2
      simp only [says, Bool.false_eq_true, ite_false, List.mem_append]
      exact ⟨fun p hp => hp.elim (h1.1 p) (h2.1 p), fun p hp => hp.elim (h1.2 p) (h2.2 p)⟩
    · simp [says]
  | .eqs x s, b, h => by
    unfold says; split <;> rename_i e <;> try (cases e; done)
    · cases e
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, true_and, and_true] <;> exact .tag h
    · simp
  | .var _, _, _ | .big .., _, _ | .num .., _, _ | .str _, _, _ | .bool _, _, _ | .null, _, _ | .obj .., _, _ | .arr _, _, _ | .spread .., _, _
  | .mem .., _, _ | .idx .., _, _ | .cond .., _, _ | .call .., _, _ | .prim .., _, _ | .host .., _, _ | .isNull _, _, _ | .ncmp .., _, _ => by simp [says]
theorem says_means {e : JE} {b} (h : Means K c ρ e (.bool b)) : (∀ p ∈ (says b e).1, Tests K c ρ p.1 p.2 true) ∧ ∀ p ∈ (says b e).2, Tests K c ρ p.1 p.2 false := by
  rcases h with h | ⟨e0, s, b', rfl, h, e⟩ | ⟨e0, s, b', rfl, h, e⟩
  · exact says_ok h
  · cases e; cases b <;> simpa [says] using h
  · cases e; cases b' <;> simpa [says] using h

/-- What a test says of a value at a path. -/
theorem test_fact (hs : State W c ρ σ) {e0 s b p t} (h : Tests K c ρ e0 s b) (hp : key e0 = some p) (ht : ty c e0 = some t) {w v d} (hw : look ρ p = some w)
    (hd : W.data t = some d) (hv : Same W t w v) : b = true ↔ Is d s w := by
  obtain ⟨w', h1, h2⟩ := tests_ok hs h
  have := (key_look h1 hp).2; rw [hw] at this; cases this
  exact (h2 t v d hd hv (fun t' e => by rw [ht] at e; cases e; rfl)).2
theorem learn'_ok (hs : State W c ρ σ) {e b} (h : Means K c ρ e (.bool b)) : State W (c.learn' b e) ρ σ := by
  obtain ⟨h1, h2⟩ := says_means h
  refine { hs with facts := ?_, named := ?_, still := ?_, nots := ?_ }
  · intro p t k ns hm w v d hw hd hv
    rcases List.mem_append.1 hm with hm | hm
    · simp only [List.mem_filterMap, Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
      obtain ⟨⟨e0, s⟩, hm', f, ⟨p', hp, t', ht, e'⟩, e⟩ := hm
      cases e'
      cases e
      exact (test_fact hs (h1 _ hm') hp ht hw hd hv).1 rfl
    · exact hs.facts _ _ _ _ hm _ _ _ hw hd hv
  · intro p t k ns hm
    rcases List.mem_append.1 hm with hm | hm
    · simp only [List.mem_filterMap, Option.map_eq_some_iff] at hm
      obtain ⟨_, _, _, _, e⟩ := hm; cases e
    · exact hs.named _ _ _ _ hm
  · intro p t k ns hm
    rcases List.mem_append.1 hm with hm | hm
    · simp only [List.mem_filterMap, Option.map_eq_some_iff] at hm
      obtain ⟨_, _, _, _, e⟩ := hm; cases e
    · exact hs.still _ _ _ _ hm
  · intro p t k hm w v d hw hd hv
    rcases List.mem_append.1 hm with hm | hm
    · simp only [List.mem_filterMap, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
      obtain ⟨⟨e0, s⟩, hm', p', hp, t', ht, e⟩ := hm
      cases e
      exact fun hi => absurd ((test_fact hs (h2 _ hm') hp ht hw hd hv).2 hi) (by simp)
    · exact hs.nots _ _ _ hm _ _ _ hw hd hv
theorem learn_ok : ∀ {e : JE} {c : Cx} {b}, State W c ρ σ → DEv K ρ e (.bool b) → State W (c.learn b e) ρ σ
  | .and x y, c, b, hs, h => by
    cases b
    · simpa [Cx.learn] using hs
    · cases h with | andT h1 h2 => simpa [Cx.learn] using learn_ok (learn_ok hs h1) h2
  | .or x y, c, b, hs, h => by
    cases b
    · cases h with | orF h1 h2 => simpa [Cx.learn] using learn_ok (learn_ok hs h1) h2
    · simpa [Cx.learn] using hs
  | .not e, c, b, hs, h => by
    generalize hj : J.bool b = j at h
    cases h with | not h => cases hj; simpa only [Cx.learn, Bool.not_not] using learn_ok hs h
  | .var _, _, _, hs, h | .big .., _, _, hs, h | .num .., _, _, hs, h | .str _, _, _, hs, h | .bool _, _, _, hs, h | .null, _, _, hs, h | .obj .., _, _, hs, h
  | .arr _, _, _, hs, h | .spread .., _, _, hs, h | .mem .., _, _, hs, h | .idx .., _, _, hs, h | .cond .., _, _, hs, h | .call .., _, _, hs, h
  | .prim .., _, _, hs, h | .host .., _, _, hs, h | .isNull _, _, _, hs, h | .ncmp .., _, _, hs, h | .eqs .., _, _, hs, h => learn'_ok hs (norm_means h)

end Leanto.Backend.Rust.Tree
