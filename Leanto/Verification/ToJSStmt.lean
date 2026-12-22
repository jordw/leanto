import Leanto.Verification.ToJSExpr
/-! Statements: environments, assignments, and how pieces of code fit together. -/
namespace Leanto.Verification.ToJS
open Leanto.Verification Leanto.Core
variable [Lang] [JHost]
set_option linter.unusedSectionVars false

/-! ## Environments -/

theorem set_length (ρ : JEnv) (x w) : (ρ.set x w).length = ρ.length := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih => obtain ⟨y, v⟩ := p; simp only [JEnv.set]; split <;> simp [ih]

theorem set_append {ext ρ : JEnv} {x w} (h : x ∉ ext.map (·.1)) : JEnv.set (ext ++ ρ) x w = ext ++ JEnv.set ρ x w := by
  induction ext with
  | nil => rfl
  | cons p ext ih =>
    obtain ⟨y, v⟩ := p
    simp at h
    simp only [List.cons_append, JEnv.set]
    rw [ite_eq_right (by rintro rfl; exact h.1 rfl), ih (by simpa using h.2)]

theorem lookup_set_ne {ρ : JEnv} {x y w} (h : y ≠ x) : (ρ.set x w).lookup y = ρ.lookup y := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih =>
    obtain ⟨z, v⟩ := p
    simp only [JEnv.set]
    split
    · subst_vars; have : (y == z) = false := by simpa using h
      simp [List.lookup, this]
    · simp [List.lookup, ih]

theorem lookup_set_eq {ρ : JEnv} {x w v} (h : ρ.lookup x = some v) : (ρ.set x w).lookup x = some w := by
  induction ρ with
  | nil => simp at h
  | cons p ρ ih =>
    obtain ⟨z, v'⟩ := p
    simp only [JEnv.set]
    split
    · subst_vars; simp [List.lookup]
    · rename_i hne
      have : (x == z) = false := by simpa using hne
      simp [List.lookup, this] at h ⊢; exact ih h

theorem pop_self (ρ : JEnv) : pop ρ ρ = ρ := by simp [pop]
theorem pop_same {ρ ρ' : JEnv} (h : ρ'.length = ρ.length) : pop ρ ρ' = ρ' := by simp [pop, h]
theorem pop_cons {a b : String × J} {ρ ρ' ρ'' : JEnv} (h : pop (a :: ρ) ρ' = b :: ρ'') (hl : ρ''.length = ρ.length) : pop ρ ρ' = ρ'' := by
  unfold pop at h ⊢
  have hlen := congrArg List.length h
  simp only [List.length_drop, List.length_cons] at hlen
  have e : ρ'.length - ρ.length = (ρ'.length - (ρ.length + 1)) + 1 := by omega
  rw [e, ← List.drop_drop]
  simp only [List.length_cons] at h
  rw [h]; rfl
theorem pop_append {ρ ext base : JEnv} (h : base.length ≤ ρ.length) (hl : ρ.length ≤ ext.length + base.length) :
    ∃ ext', pop ρ (ext ++ base) = ext' ++ base ∧ ρ.length = ext'.length + base.length ∧ ext' ⊆ ext := by
  refine ⟨ext.drop (ext.length + base.length - ρ.length), ?_, ?_, List.drop_subset _ _⟩
  · unfold pop
    rw [List.length_append, List.drop_append_of_le_length (by omega)]
  · simp; omega

/-! ## Names an expression doesn't mention -/

theorem not_mentioned {P p} : ∀ n, (∀ e, mentions p n e = false → ∀ {ρ ρ' w}, (∀ y, y ≠ p → ρ.lookup y = ρ'.lookup y) →
    JEv P ρ e w → JEv P ρ' e w) := by
  intro n
  induction n with
  | zero => intro e h; simp [mentions] at h
  | succ n ih =>
    have list : ∀ es, es.any (mentions p n) = false → ∀ {ρ ρ' ws}, (∀ y, y ≠ p → ρ.lookup y = ρ'.lookup y) →
        JEvs P ρ es ws → JEvs P ρ' es ws := by
      intro es
      induction es with
      | nil => intro _ _ _ _ _ h; cases h; exact .nil
      | cons e es ihs =>
        intro h _ _ _ hp hj
        simp only [List.any_cons, Bool.or_eq_false_iff] at h
        cases hj with | cons h1 h2 => exact .cons (ih e h.1 hp h1) (ihs h.2 hp h2)
    intro e h ρ ρ' w hp hj
    cases hj <;> simp only [mentions, Bool.or_eq_false_iff] at h
    case var h' => exact .var (by rw [← hp _ (by rintro rfl; simp at h)]; exact h')
    case big => exact .big
    case str => exact .str
    case num => exact .num
    case ncmp h1 h2 => exact .ncmp (ih _ h.1 hp h1) (ih _ h.2 hp h2)
    case bool => exact .bool
    case null => exact .null
    case obj h' => exact .obj (list _ h hp h')
    case arr h' => exact .arr (list _ h hp h')
    case spread h' h1 h2 => exact .spread (ih _ h.1 hp h1) h' (list _ h.2 hp h2)
    case mem h1 h2 => exact .mem (ih _ h hp h1) h2
    case idx h1 h2 => exact .idx (ih _ h hp h1) h2
    case isNull h1 => exact .isNull (ih _ h hp h1)
    case eqs h1 => exact .eqs (ih _ h hp h1)
    case not h1 => exact .not (ih _ h hp h1)
    case andF h1 => exact .andF (ih _ h.1 hp h1)
    case andT h1 h2 => exact .andT (ih _ h.1 hp h1) (ih _ h.2 hp h2)
    case orT h1 => exact .orT (ih _ h.1 hp h1)
    case orF h1 h2 => exact .orF (ih _ h.1 hp h1) (ih _ h.2 hp h2)
    case cond t h1 h2 =>
      refine .cond (ih _ h.1.1 hp h1) ?_
      cases t
      · exact ih _ h.2 hp h2
      · exact ih _ h.1.2 hp h2
    case call => exact .call (list _ h hp ‹_›) ‹_› ‹_› ‹_› ‹_›
    case callLoop => exact .callLoop (list _ h hp ‹_›) ‹_› ‹_› ‹_› ‹_›
    case prim h1 h2 => exact .prim (list _ h hp h1) h2
    case host h1 h2 h3 h4 => exact .host (ih _ h.1 hp h1) (list _ h.2 hp h2) h3 h4

/-! ## The assignments before the next turn of a loop -/

theorem isVar_eq {p e} (h : isVar p e = true) : e = .var p := by
  unfold isVar at h; split at h
  · simp at h; rw [h]
  · cases h

theorem lookup_append_right {ext ρ : JEnv} {x} (h : x ∉ ext.map (·.1)) : (ext ++ ρ).lookup x = ρ.lookup x := by
  induction ext with
  | nil => rfl
  | cons p ext ih =>
    obtain ⟨y, v⟩ := p
    simp at h
    have : (x == y) = false := by simpa using h.1
    simp [List.lookup, this, ih (by simpa using h.2)]

theorem set_zip {ps : List String} {cur : List J} {p : String} {w : J} (hl : cur.length = ps.length) :
    ∃ cur', JEnv.set (ps.zip cur) p w = ps.zip cur' ∧ cur'.length = ps.length := by
  induction ps generalizing cur with
  | nil => exact ⟨cur, rfl, hl⟩
  | cons q ps ih =>
    match cur, hl with
    | c :: cur, hl =>
      simp only [List.zip_cons_cons, JEnv.set]
      split
      · exact ⟨w :: cur, rfl, hl⟩
      · obtain ⟨cur', a, b⟩ := ih (cur := cur) (by simpa using hl)
        exact ⟨c :: cur', by rw [a]; rfl, by simp [b]⟩

theorem zip_lookup_some {ps : List String} {cur : List J} (hl : cur.length = ps.length) {p} (hp : p ∈ ps) :
    ∃ v, (ps.zip cur).lookup p = some v := by
  induction ps generalizing cur with
  | nil => cases hp
  | cons q ps ih =>
    match cur, hl with
    | c :: cur, hl =>
      simp only [List.zip_cons_cons, List.lookup]
      split
      · exact ⟨_, rfl⟩
      · rename_i hne
        have : p ≠ q := by simpa using hne
        exact ih (by simpa using hl) (by simpa [this] using hp)

/-- The same names with the same values are the same environment. -/
theorem zip_eq {ps : List String} (hn : ps.Nodup) {a b : List J} (ha : a.length = ps.length) (hb : b.length = ps.length)
    (h : ∀ p ∈ ps, (ps.zip a).lookup p = (ps.zip b).lookup p) : a = b := by
  induction ps generalizing a b with
  | nil => simp at ha hb; rw [ha, hb]
  | cons q ps ih =>
    match a, b, ha, hb with
    | x :: a, y :: b, ha, hb =>
      have hn' := List.nodup_cons.mp hn
      have h0 := h q List.mem_cons_self
      simp at h0; subst h0
      congr 1
      refine ih hn'.2 (by simpa using ha) (by simpa using hb) ?_
      intro p hp
      have hne : (p == q) = false := by simp; rintro rfl; exact hn'.1 hp
      have := h p (List.mem_cons_of_mem _ hp)
      simpa [List.lookup, hne] using this

/-- The environment ends with the parameters, and nothing else has a parameter's name. -/
def Frame (ps : List String) (ρ : JEnv) : Prop :=
  ∃ ext cur, ρ = ext ++ ps.zip cur ∧ cur.length = ps.length ∧ ∀ p ∈ ps, p ∉ ext.map (·.1)

theorem Frame.push {ps ρ y w} (h : Frame ps ρ) (hy : y ∉ ps) : Frame ps ((y, w) :: ρ) := by
  obtain ⟨ext, cur, rfl, a, b⟩ := h
  refine ⟨(y, w) :: ext, cur, rfl, a, ?_⟩
  intro p hp; simp; exact ⟨by rintro rfl; exact hy hp, by simpa using b p hp⟩
theorem Frame.set {ps ρ p w} (h : Frame ps ρ) (hp : p ∈ ps) : Frame ps (ρ.set p w) := by
  obtain ⟨ext, cur, rfl, a, b⟩ := h
  rw [set_append (b p hp)]
  obtain ⟨cur', c, d⟩ := set_zip (p := p) (w := w) a
  exact ⟨ext, cur', by rw [c], d, b⟩
theorem Frame.look {ps ρ p} (h : Frame ps ρ) (hp : p ∈ ps) : ∃ v, ρ.lookup p = some v := by
  obtain ⟨ext, cur, rfl, a, b⟩ := h
  rw [lookup_append_right (b p hp)]; exact zip_lookup_some a hp

/-- The sets at the end of `assigns`. -/
theorem late_ok {JP ps} {T : String → J} : ∀ (late : List (String × String)) (ρ : JEnv), Frame ps ρ →
    (∀ q ∈ late, q.1 ∈ ps ∧ q.2 ∉ ps ∧ ρ.lookup q.2 = some (T q.1)) →
    (∀ p ∈ ps, p ∉ late.map (·.1) → ρ.lookup p = some (T p)) →
    ∃ ρ', JSs JP ρ (late.map (fun p => .set p.1 (.var p.2)) ++ [.cont]) (.cont ρ') ∧ Frame ps ρ' ∧ ρ'.length = ρ.length ∧
      ∀ p ∈ ps, ρ'.lookup p = some (T p) := by
  intro late
  induction late with
  | nil => intro ρ hf _ h; exact ⟨ρ, .cont, hf, rfl, fun p hp => h p hp (by simp)⟩
  | cons q late ih =>
    intro ρ hf h1 h2
    obtain ⟨p, t⟩ := q
    obtain ⟨hp, ht, hl⟩ := h1 (p, t) List.mem_cons_self
    obtain ⟨old, ho⟩ := hf.look hp
    obtain ⟨ρ', a, b, c, d⟩ := ih (ρ.set p (T p)) (hf.set hp) (by
        intro q hq
        obtain ⟨x, y, z⟩ := h1 q (List.mem_cons_of_mem _ hq)
        exact ⟨x, y, by rw [lookup_set_ne (by rintro h; exact y (h ▸ hp))]; exact z⟩) (by
        intro p' hp' hn
        by_cases e : p' = p
        · subst e; exact lookup_set_eq ho
        · rw [lookup_set_ne e]; exact h2 p' hp' (by simp [e]; simpa using hn))
    exact ⟨ρ', .set (.var hl) a, b, by rw [c, set_length], d⟩

theorem assigns_ok {JP ps Ts fns} {T : String → J} : ∀ (r : List (String × JE)) (u : List String) (late : List (String × String)) (ρ : JEnv) ss,
    assigns fns Ts u late r = some ss → Frame ps ρ → ps ⊆ u → (r.map (·.1)).Nodup → (∀ q ∈ r, q.1 ∈ ps ∧ q.1 ∉ late.map (·.1)) →
    (∀ q ∈ r, Evals JP u ρ q.2 (T q.1)) →
    (∀ q ∈ late, q.1 ∈ ps ∧ q.2 ∉ ps ∧ q.2 ∈ u ∧ ρ.lookup q.2 = some (T q.1)) →
    (∀ p ∈ ps, p ∉ late.map (·.1) → p ∉ r.map (·.1) → ρ.lookup p = some (T p)) →
    ∃ ρ', JSs JP ρ ss (.cont ρ') ∧ Frame ps ρ' ∧ ρ.length ≤ ρ'.length ∧ ∀ p ∈ ps, ρ'.lookup p = some (T p) := by
  intro r
  induction r with
  | nil =>
    intro u late ρ ss h hf hu _ _ _ hl hd
    simp [assigns] at h; subst h
    obtain ⟨ρ', a, b, c, d⟩ := late_ok (JP := JP) late ρ hf (fun q hq => let ⟨x, y, _, z⟩ := hl q hq; ⟨x, y, z⟩) (fun p hp hn => hd p hp hn (by simp))
    exact ⟨ρ', by simpa using a, b, by omega, d⟩
  | cons q r ih =>
    obtain ⟨p, e⟩ := q
    intro u late ρ ss h hf hu hn hm he hl hd
    simp only [List.map_cons, List.nodup_cons] at hn
    have hp := hm (p, e) List.mem_cons_self
    have hev := he (p, e) List.mem_cons_self
    have hm' : ∀ q ∈ r, q.1 ∈ ps ∧ q.1 ∉ late.map (·.1) := fun q hq => hm q (List.mem_cons_of_mem _ hq)
    unfold assigns at h
    split at h
    · rename_i hv
      have e' := isVar_eq hv; subst e'
      refine ih u late ρ ss h hf hu hn.2 hm' (fun q hq => he q (List.mem_cons_of_mem _ hq)) hl ?_
      intro p' hp' h1 h2
      by_cases ee : p' = p
      · subst ee; have := hev ρ Agree.refl; cases this; assumption
      · exact hd p' hp' h1 (by simp [ee]; simpa using h2)
    · split at h
      · -- through a temporary
        simp only at h
        split at h
        · cases h
        · rename_i hfr
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨ss', h, rfl⟩ := h
          generalize fresh fns u (p ++ "_") = t at *
          have ht : t ∉ u := not_taken hfr
          have htp : t ∉ ps := fun h => ht (hu h)
          obtain ⟨ρ', a, b, c, d⟩ := ih (t :: u) (late ++ [(p, t)]) ((t, T p) :: ρ) ss' h (hf.push htp)
            (fun _ hx => List.mem_cons_of_mem _ (hu hx)) hn.2
            (fun q hq => ⟨(hm' q hq).1, by
              have := (hm' q hq).2
              simp at this ⊢
              refine ⟨this, ?_⟩
              rintro rfl; exact hn.1 (List.mem_map_of_mem hq)⟩)
            (fun q hq => (he q (List.mem_cons_of_mem _ hq)).mono (fun _ h => List.mem_cons_of_mem _ h) (Agree.push ht))
            (by
              intro q hq
              simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with hq | rfl
              · obtain ⟨x, y, z, w⟩ := hl q hq
                refine ⟨x, y, List.mem_cons_of_mem _ z, ?_⟩
                have : (q.2 == t) = false := by simp; rintro h; exact ht (h ▸ z)
                simp [List.lookup, this, w]
              · exact ⟨hp.1, htp, List.mem_cons_self, by simp [List.lookup]⟩)
            (by
              intro p' hp' h1 h2
              simp at h1
              have : (p' == t) = false := by simp; rintro h; exact htp (h ▸ hp')
              simp only [List.lookup, this]
              exact hd p' hp' (by simpa using h1.1) (by simp [h1.2]; simpa using h2))
          exact ⟨ρ', .const (hev ρ Agree.refl) a, b, by simp at c; omega, d⟩
      · -- at once
        rename_i hment
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨ss', h, rfl⟩ := h
        obtain ⟨old, ho⟩ := hf.look hp.1
        have hpu : p ∈ u := hu hp.1
        obtain ⟨ρ', a, b, c, d⟩ := ih u late (ρ.set p (T p)) ss' h (hf.set hp.1) hu hn.2 hm'
          (by
            intro q hq ρ'' ha
            have hne : mentions p 100 q.2 = false := by
              simp only [Bool.not_eq_true, List.any_eq_false] at hment
              simpa using hment q hq
            -- with `p` as it was, the expression has its value; it doesn't mention `p`
            refine not_mentioned (p := p) 100 q.2 hne (ρ := (p, old) :: ρ'') ?_ (he q (List.mem_cons_of_mem _ hq) _ ?_)
            · intro y hy; have : (y == p) = false := by simpa using hy
              simp [List.lookup, this]
            · intro y hy
              by_cases e1 : y = p
              · subst e1; simp [List.lookup, ho]
              · have : (y == p) = false := by simpa using e1
                simp only [List.lookup, this]
                rw [← ha y hy, lookup_set_ne e1])
          (by
            intro q hq
            obtain ⟨x, y, z, w⟩ := hl q hq
            exact ⟨x, y, z, by rw [lookup_set_ne (by rintro h; exact y (h ▸ hp.1))]; exact w⟩)
          (by
            intro p' hp' h1 h2
            by_cases e1 : p' = p
            · subst e1; exact lookup_set_eq ho
            · rw [lookup_set_ne e1]; exact hd p' hp' h1 (by simp [e1]; simpa using h2))
        exact ⟨ρ', .set (hev ρ Agree.refl) a, b, by rw [set_length] at c; exact c, d⟩

end Leanto.Verification.ToJS
