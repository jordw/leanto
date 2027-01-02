import Leanto.Verification.ToJSOps
/-! An expression `ex` writes evaluates to the term's value. -/
namespace Leanto.Verification.ToJS
open Leanto.Verification Leanto.Core
variable [Lang] [JHost]
set_option linter.unusedSectionVars false

/-- The two environments give the names in `u` the same values. -/
def Agree (u : List String) (a b : JEnv) : Prop := ∀ y ∈ u, a.lookup y = b.lookup y

theorem Agree.refl {u a} : Agree u a a := fun _ _ => rfl
theorem Agree.trans {u a b c} (h : Agree u a b) (h' : Agree u b c) : Agree u a c :=
  fun y hy => (h y hy).trans (h' y hy)
theorem Agree.mono {u u' a b} (hs : u ⊆ u') (h : Agree u' a b) : Agree u a b := fun y hy => h y (hs hy)
theorem Agree.push {u a y w} (hy : y ∉ u) : Agree u a ((y, w) :: a) := by
  intro z hz
  have : (z == y) = false := by simp; rintro rfl; exact hy hz
  simp [List.lookup, this]

/-- `j` evaluates to `w` wherever the names in `u` have the values they have in `jρ`. -/
def Evals (JP : JProg) (u : List String) (jρ : JEnv) (j : JE) (w : J) : Prop := ∀ ρ', Agree u jρ ρ' → JEv JP ρ' j w
def Evalss (JP : JProg) (u : List String) (jρ : JEnv) (js : List JE) (ws : List J) : Prop :=
  ∀ ρ', Agree u jρ ρ' → JEvs JP ρ' js ws

theorem Evals.mono {JP u u' jρ jρ' j w} (hs : u ⊆ u') (ha : Agree u jρ jρ') (h : Evals JP u jρ j w) : Evals JP u' jρ' j w :=
  fun ρ' h' => h ρ' (ha.trans (h'.mono hs))

/-- What `σ` says is read for each core variable is its value. -/
def EnvOK (D : Types) (JP : JProg) (u : List String) (σ : Sub) (ρ : Env) (jρ : JEnv) : Prop :=
  ∀ x j τ, σ.lookup x = some (j, τ) → ∃ v w, ρ.lookup x = some v ∧ Evals JP u jρ j w ∧ Rep D τ v w

theorem EnvOK.mono {D JP u u' σ ρ jρ jρ'} (hs : u ⊆ u') (ha : Agree u jρ jρ') (h : EnvOK D JP u σ ρ jρ) :
    EnvOK D JP u' σ ρ jρ' := by
  intro x j τ hx
  obtain ⟨v, w, a, b, c⟩ := h x j τ hx
  exact ⟨v, w, a, b.mono hs ha, c⟩

theorem EnvOK.cons {D JP u σ ρ jρ x j τ v w} (h : EnvOK D JP u σ ρ jρ) (he : Evals JP u jρ j w) (hr : Rep D τ v w) :
    EnvOK D JP u ((x, (j, τ)) :: σ) ((x, v) :: ρ) jρ := by
  intro y j' τ' hy
  simp only [List.lookup] at hy ⊢
  split at hy
  · cases hy; exact ⟨v, w, rfl, he, hr⟩
  · exact h y j' τ' hy

/-! ## A value is held in one way -/

mutual
theorem rep_unique {D t v a b} (h : Rep D t v a) (h' : Rep D t v b) : a = b := by
  match h, h' with
  | .nat, .nat => rfl
  | .int, .int => rfl
  | .str, .str => rfl
  | .char _, .char _ => rfl
  | .u _, .u _ => rfl
  | .fn _, .fn _ => rfl
  | .arr h, .arr h' => rw [repL_unique h h']
  | .data h1 h2 h3, .data h1' h2' h3' =>
    rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'; rw [repL_unique h3 h3']
theorem repL_unique {D ts vs as bs} (h : RepL D ts vs as) (h' : RepL D ts vs bs) : as = bs := by
  match h, h' with
  | .nil, .nil => rfl
  | .cons h1 h2, .cons h1' h2' => rw [rep_unique h1 h1', repL_unique h2 h2']
end

/-! ## Arms -/

theorem arm_env {D l d t c fs vs js JP u jρ j σ ρ} (hok : okShape D d = true) (hd : D.get l = some d)
    (hc : d.ctors[t]? = some (c, fs)) (hl : RepL D (fs.map (·.2)) vs js)
    (hj : Evals JP u jρ j (build d.shape t c (fs.map (·.1)) js)) (h : EnvOK D JP u σ ρ jρ)
    {xs : List String} (hx : xs.length = fs.length) :
    EnvOK D JP u (armSub d.shape j 0 xs fs ++ σ) (xs.zip vs ++ ρ) jρ := by
  have key : ∀ (xs : List String) (fs' : List (String × Ty)) (vs' : List V) (i0 : Nat),
      xs.length = fs'.length → fs'.length = vs'.length →
      (∀ i f τ, fs'[i]? = some (f, τ) → fs[i0 + i]? = some (f, τ)) → (∀ i v, vs'[i]? = some v → vs[i0 + i]? = some v) →
      EnvOK D JP u (armSub d.shape j i0 xs fs' ++ σ) (xs.zip vs' ++ ρ) jρ := by
    intro xs
    induction xs with
    | nil => intro fs' vs' i0 _ _ _ _; cases fs' <;> simpa [armSub] using h
    | cons x xs ih =>
      intro fs' vs' i0 h1 h2 h3 h4
      match fs', vs', h1, h2 with
      | (f, τ) :: fs', v :: vs', h1, h2 =>
        have hi := h3 0 f τ rfl
        have hv := h4 0 v rfl
        simp only [armSub, List.zip_cons_cons, List.cons_append]
        have hw : ∃ w, Evals JP u jρ (fieldE d.shape i0 f j) w ∧ Rep D τ v w := by
          obtain ⟨v', w, a, b, c', e⟩ := field_ok hok hd hc hl hi (hj jρ Agree.refl)
          rw [show i0 + 0 = i0 from rfl] at hv a
          rw [hv] at a; cases a
          refine ⟨w, ?_, c'⟩
          intro ρ' ha
          obtain ⟨_, w', _, b', _, e'⟩ := field_ok hok hd hc hl hi (hj ρ' ha)
          rw [e] at e'; cases e'; exact b'
        obtain ⟨w, hw, hr⟩ := hw
        refine EnvOK.cons (ih fs' vs' (i0 + 1) (by simpa using h1) (by simpa using h2) ?_ ?_) hw hr
        · intro i f τ hh; have := h3 (i + 1) f τ (by simpa using hh); rw [← this]; congr 1; omega
        · intro i v hh; have := h4 (i + 1) v (by simpa using hh); rw [← this]; congr 1; omega
  exact key xs fs vs 0 hx (by simpa using hl.length.1) (by simp) (by simp)

/-! ## Conditions -/

theorem asNum_ok [LangOK] {P ρ c e x v} (hx : asNum c e = some x) (h : JEv P ρ e v) :
    ∃ n : Nat, v = Lang.nat n ∧ JEv P ρ x (.num n) := by
  unfold asNum at hx
  split at hx
  · cases hx; cases h; rename_i h1 h2; cases h1; rename_i h1 h3; cases h3
    obtain ⟨n, rfl, hn⟩ := LangOK.charToNat h2
    exact ⟨n, hn, h1⟩
  · split at hx
    · cases hx
    · rename_i hw; cases hx; cases h; rename_i h1 h2; cases h1; rename_i h1 h3; cases h3
      obtain ⟨n, rfl, hn⟩ := LangOK.uToNat hw h2
      exact ⟨n, hn, h1⟩
  · split at hx
    · cases hx; cases h; exact ⟨_, rfl, .num⟩
    · cases hx
  · cases hx

theorem mkPrim_ok [LangOK] {P ρ o js ws w} (h : JEvs P ρ js ws) (hw : Lang.op o ws = some w) : JEv P ρ (mkPrim o js) w := by
  unfold mkPrim
  split
  · split
    · rename_i i hi
      cases h; rename_i h1 h2; cases h1; cases h2
      rw [LangOK.charOfNat hi.2 hw]; exact .num
    · exact .prim h hw
  · split
    · rename_i a b _ _ _ c x y hc hx hy
      cases h; rename_i h1 h2; cases h2; rename_i h2 h3; cases h3
      obtain ⟨m, rfl, hm⟩ := asNum_ok hx h1
      obtain ⟨n, rfl, hn⟩ := asNum_ok hy h2
      rw [LangOK.cmp hc hw]
      exact .ncmp hm hn
    · exact .prim h hw
  · exact .prim h hw

theorem mkNot_ok {P ρ e b} (h : JEv P ρ e (.bool b)) : JEv P ρ (mkNot e) (.bool !b) := by
  unfold mkNot
  split
  · cases h; rename_i h; simpa using h
  · cases h; exact .bool
  · exact .not h

theorem isB_eq {b e} (h : isB b e = true) : e = .bool b := by
  unfold isB at h; split at h
  · simp at h; rw [h]
  · cases h

theorem always_ok {P ρ b e t} (h : always b e = true) (he : JEv P ρ e (.bool t)) : t = b := by
  fun_induction always b e generalizing t with
  | case1 b c => cases he; exact (eq_of_beq h).symm
  | case2 b e ih => cases he with | not h1 => rw [ih h h1]; simp
  | case3 x y ihx ihy =>
    simp only [Bool.and_eq_true] at h
    cases he with
    | andF h1 => exact ihx h.1 h1
    | andT _ h2 => exact ihy h.2 h2
  | case4 b x y hb ihx ihy =>
    simp only [Bool.or_eq_true] at h
    cases he with
    | andF _ => simpa using hb
    | andT h1 h2 =>
      rcases h with h | h
      · exact absurd (ihx h h1) (by decide)
      · simpa [ihy h h2] using hb
  | case5 x y ihx ihy =>
    simp only [Bool.or_eq_true] at h
    cases he with
    | orT _ => rfl
    | orF h1 h2 =>
      rcases h with h | h
      · exact absurd (ihx h h1) (by decide)
      · exact ihy h h2
  | case6 b x y hb ihx ihy =>
    simp only [Bool.and_eq_true] at h
    cases he with
    | orT h1 => exact absurd (ihx h.1 h1) (by decide)
    | orF _ h2 => simpa [ihy h.2 h2] using hb
  | case7 => cases h

theorem mkCond_ok {P ρ c a b t w} (hc : JEv P ρ c (.bool t)) (h : JEv P ρ (if t then a else b) w) : JEv P ρ (mkCond c a b) w := by
  unfold mkCond
  split
  · rename_i hh; rw [always_ok hh hc] at h; simpa using h
  split
  · rename_i hh; rw [always_ok hh hc] at h; simpa using h
  split
  · rename_i hh; simp only [Bool.and_eq_true] at hh; rw [isB_eq hh.1, isB_eq hh.2] at h
    cases t <;> (simp at h; cases h; exact hc)
  split
  · rename_i hh; simp only [Bool.and_eq_true] at hh; rw [isB_eq hh.1, isB_eq hh.2] at h
    have := mkNot_ok hc
    cases t <;> (simp at h; cases h; exact this)
  split
  · rename_i hh; rw [isB_eq hh] at h
    cases t
    · simp at h; cases h; exact .andF hc
    · exact .andT hc (by simpa using h)
  split
  · rename_i hh; rw [isB_eq hh] at h
    cases t
    · exact .orF hc (by simpa using h)
    · simp at h; cases h; exact .orT hc
  split
  · rename_i hh; rw [isB_eq hh] at h
    cases t
    · exact .andT (mkNot_ok hc) (by simpa using h)
    · simp at h; cases h; exact .andF (mkNot_ok hc)
  split
  · rename_i hh; rw [isB_eq hh] at h
    cases t
    · simp at h; cases h; exact .orT (mkNot_ok hc)
    · exact .orF (mkNot_ok hc) (by simpa using h)
  · exact .cond hc h

/-! ## Values of a type -/

theorem Evs_get [Oracle] {P ρ es vs} (h : Evs P ρ es vs) : ∀ {i : Nat} {e : E}, es[i]? = some e → ∃ v, vs[i]? = some v ∧ Ev P ρ e v := by
  induction es generalizing vs with
  | nil => intro i e h; simp at h
  | cons a es ih =>
    cases h with
    | cons h1 h2 =>
      intro i e hi
      cases i with
      | zero => simp at hi; subst hi; exact ⟨_, rfl, h1⟩
      | succ i => simp at hi; simpa using ih h2 hi

theorem JEvs_length {P ρ es ws} (h : JEvs P ρ es ws) : es.length = ws.length := by
  induction es generalizing ws with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | cons _ h => simp [ih h]

theorem Evs_length [Oracle] {P ρ es vs} (h : Evs P ρ es vs) : es.length = vs.length := by
  induction es generalizing vs with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | cons _ h => simp [ih h]

theorem con_ok [Oracle] {D l d t c fs P JP u σ ρ jρ es vs js ws} (hok : okShape D d = true) (hd : D.get l = some d)
    (hc : d.ctors[t]? = some (c, fs)) (hes : Evs P ρ es vs) (he : EnvOK D JP u σ ρ jρ)
    (hj : Evalss JP u jρ js ws) (hr : RepL D (fs.map (·.2)) vs ws) :
    Evals JP u jρ (conE σ l d t c (fs.map (·.1)) es js) (build d.shape t c (fs.map (·.1)) ws) := by
  have base : Evals JP u jρ (buildE d.shape t c (fs.map (·.1)) js) (build d.shape t c (fs.map (·.1)) ws) :=
    fun ρ' ha => build_ok (hj ρ' ha)
  unfold conE
  split
  · rename_i hs
    split
    · rename_i x _
      split
      · rename_i j t' hx
        split
        · subst t'
          obtain ⟨vx, wx, hvx, hjx, hrx⟩ := he x j _ hx
          cases hrx with
          | @data _ d' t' c' fs' vs' os h1 h2 h3 =>
          rw [hd] at h1; cases h1
          have hone : t' = t := by
            have hs' := hok
            unfold okShape at hs'
            simp only [Bool.and_eq_true, hs] at hs'
            match hcs : d.ctors, hs'.2 with
            | [_], _ =>
              have a := (List.getElem?_eq_some_iff.mp hc).1
              have b := (List.getElem?_eq_some_iff.mp h2).1
              rw [hcs] at a b; simp at a b; omega
          subst hone
          rw [hc] at h2; cases h2
          have hn := ok_names hok hc
          have l1 := h3.length; have l2 := hr.length
          have l3 := JEvs_length (hj jρ Agree.refl)
          have l4 := Evs_length hes
          intro ρ' ha
          simp only [List.length_map] at l1 l2
          obtain ⟨ws', a, _, b⟩ := override_ok (l := l) (x := x) (os := os) (ws := ws) (es := es) (js := js) hn.1
            (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (hj ρ' ha) 0 (by
              intro i e hi hf
              simp only [Nat.zero_add] at hf
              obtain ⟨v, hv, hev⟩ := Evs_get hes hi
              unfold isFieldOf at hf
              split at hf
              · rename_i l2 i2 y2
                simp only [Bool.and_eq_true, beq_iff_eq] at hf
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hf
                cases hev with
                | field h5 h6 =>
                  cases h5 with
                  | var h7 =>
                    rw [hvx] at h7; cases h7
                    have hlt : i2 < (fs.map (·.2)).length := by
                      have := (List.getElem?_eq_some_iff.mp hv).1
                      rw [hr.length.1]; exact this
                    obtain ⟨v1, j1, a1, b1, c1⟩ := h3.get (List.getElem?_eq_getElem hlt)
                    obtain ⟨v2, j2, a2, b2, c2⟩ := hr.get (List.getElem?_eq_getElem hlt)
                    rw [h6] at a1; cases a1
                    rw [hv] at a2; cases a2
                    rw [b1, b2, rep_unique c1 c2]
              · cases hf)
          have e1 := hjx ρ' ha
          simp only [hs, build] at e1 ⊢
          have := JEv.spread (fs := (changed l x 0 es (fs.map (·.1)) js).map (·.1)) e1 (has_changed hn.1 (by simp; omega)) a
          rw [b] at this; exact this
        · exact base
      · exact base
    · exact base
  · exact base

end Leanto.Verification.ToJS
