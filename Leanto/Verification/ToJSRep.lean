import Leanto.Verification.ToJS
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-! How values are held: building one, reading a field, and telling constructors apart. -/
namespace Leanto.Verification.ToJS
open Leanto.Verification Leanto.Core
variable [Lang] [JHost]

/-- A language whose operations give what the core's do, on values as it holds them. -/
class LangOK : Prop where
  nat_null : ∀ n, (Lang.nat n).isNull = false
  int_null : ∀ n, (Lang.int n).isNull = false
  u_null : ∀ w n, (Lang.u w n).isNull = false
  op_ok {D : Types} {o ts τ vs js v} : opTy D o ts = some τ → RepL D ts vs js → o.run vs = some v →
    ∃ w, Lang.op o js = some w ∧ Rep D τ v w
  /-- A character, and a width below 64, is a plain number. -/
  charToNat {v w} : Lang.op .charToNat [v] = some w → ∃ n : Nat, v = .num n ∧ w = Lang.nat n
  uToNat {k v w} : k ≠ 64 → Lang.op (.uToNat k) [v] = some w → ∃ n : Nat, v = .num n ∧ w = Lang.nat n
  cmp {o c m n w} : cmpOf o = some c → Lang.op o [Lang.nat m, Lang.nat n] = some w → w = .bool (c.run m n)
  charOfNat {n : Nat} {w} : n.isValidChar → Lang.op .charOfNat [Lang.nat n] = some w → w = .num n

/-- What the host's functions are to each side. The core's oracle and the language's `host` agree: the host
function `k`, given arguments of the types it takes that are how the language holds some values, returns how the
language holds what the oracle returns on those values. (A fact about the host's code; nothing else is assumed of
it. It is about the type that `k` has: no function returns what it does at every type.
tests/fixtures/small/HostHolds.lean has functions for which it is so.) -/
def HostOK [Oracle] (D : Types) : Prop :=
  ∀ k ts r vs ws v, (JHost.ty k).apply ts = some r → r.isFn = false → RepL D ts vs ws → Oracle.ext k vs = some v →
    ∃ w, JHost.host k (JHost.ty k) ws = some w ∧ Rep D r v w

/-- With no host functions on either side the agreement is empty. -/
theorem HostOK.none (D : Types) : @HostOK _ _ ⟨fun _ _ => none⟩ D := by
  intro k ts r vs ws v _ _ _ h
  simp at h

omit [JHost] in
mutual
/-- How a value is held is a matter of the types of the host's functions, not of what they return. -/
theorem _root_.Leanto.Verification.Rep.types {J J' : JHost} {D τ v w} (e : J.ty = J'.ty) (h : @Rep _ J D τ v w) : @Rep _ J' D τ v w := by
  cases h with
  | nat => exact .nat
  | int => exact .int
  | str => exact .str
  | char h => exact .char h
  | fn h => exact .fn (by rw [← e]; exact h)
  | u h => exact .u h
  | arr h => exact .arr (RepL.types e h)
  | data h h' l => exact .data h h' (RepL.types e l)
theorem _root_.Leanto.Verification.RepL.types {J J' : JHost} {D ts vs ws} (e : J.ty = J'.ty) (h : @RepL _ J D ts vs ws) : @RepL _ J' D ts vs ws := by
  cases h with
  | nil => exact .nil
  | cons h l => exact .cons (Rep.types e h) (RepL.types e l)
end
mutual
theorem _root_.Leanto.Verification.Rep.unique {D τ v w w'} (h : Rep D τ v w) (h' : Rep D τ v w') : w = w' := by
  cases h with
  | nat | int | str | char | fn | u => cases h'; rfl
  | arr h => cases h' with | arr h' => rw [RepL.unique h h']
  | data hd hc h => cases h' with | data hd' hc' h' =>
    rw [hd] at hd'; cases hd'; rw [hc] at hc'; cases hc'; rw [RepL.unique h h']
theorem _root_.Leanto.Verification.RepL.unique {D ts vs ws ws'} (h : RepL D ts vs ws) (h' : RepL D ts vs ws') : ws = ws' := by
  cases h with
  | nil => cases h'; rfl
  | cons h hs => cases h' with | cons h' hs' => rw [Rep.unique h h', RepL.unique hs hs']
end

theorem _root_.Leanto.Verification.RepL.length {D ts vs js} (h : RepL D ts vs js) : ts.length = vs.length ∧ vs.length = js.length := by
  induction ts generalizing vs js with
  | nil => cases h; simp
  | cons t ts ih => cases h with | cons _ h => have := ih h; simp; omega

theorem _root_.Leanto.Verification.RepL.get {D ts vs js} (h : RepL D ts vs js) : ∀ {i : Nat} {t : Ty}, ts[i]? = some t →
    ∃ v j, vs[i]? = some v ∧ js[i]? = some j ∧ Rep D t v j := by
  induction ts generalizing vs js with
  | nil => intro i t hi; simp at hi
  | cons t ts ih =>
    cases h with
    | cons h1 h2 =>
      intro i t' hi
      cases i with
      | zero => simp at hi; subst hi; exact ⟨_, _, rfl, rfl, h1⟩
      | succ i => simp at hi; simpa using ih h2 hi

def WF (D : Types) : Prop := ∀ l d, D.get l = some d → okShape D d = true

theorem wf_of {D : Types} (h : D.all (fun (_, d) => okShape D d) = true) : WF D := by
  intro l d hl
  unfold Types.get at hl
  split at hl
  · cases hl; rfl
  · have : (l, d) ∈ D := by
      clear h
      induction D with
      | nil => simp [List.lookup] at hl
      | cons p D ih =>
        obtain ⟨k, e⟩ := p
        simp only [List.lookup] at hl
        split at hl
        · rename_i hk; cases hl; have : l = k := by simpa using hk
          subst this; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hl)
    have := List.all_eq_true.mp h _ this
    exact this

/-- A type with an unboxed optional value has values that are never `null`. -/
theorem nonnull {D l d v w} (hd : D.get l = some d) (hs : (d.shape == .opt || d.shape == .nul) = false)
    (h : Rep D (.data l) v w) : w.isNull = false := by
  cases h with
  | data h1 h2 h3 =>
    rw [hd] at h1; cases h1
    cases hh : d.shape <;> simp_all [build, J.isNull]

theorem build_ok {P ρ s t c ns es ws} (h : JEvs P ρ es ws) : JEv P ρ (buildE s t c ns es) (build s t c ns ws) := by
  cases s <;> simp only [buildE, build]
  · exact .bool
  · cases h <;> simp [List.headD]
    · exact .null
    · assumption
  · split
    · exact .null
    · exact .obj h
  · exact .arr h
  · exact .str
  · exact .obj h
  · exact .obj (fs := "tag" :: ns) (ws := .str c :: ws) (.cons .str h)

theorem lookup_zip {α} {ns : List String} {ws : List α} (hn : ns.Nodup) :
    ∀ {i : Nat} {n : String} {w : α}, ns[i]? = some n → ws[i]? = some w → (ns.zip ws).lookup n = some w := by
  induction ns generalizing ws with
  | nil => intro i n w h; simp at h
  | cons a ns ih =>
    intro i n w h1 h2
    cases ws with
    | nil => simp at h2
    | cons b ws =>
      have hn' := List.nodup_cons.mp hn
      cases i with
      | zero => simp at h1 h2; subst h1 h2; simp [List.lookup]
      | succ i =>
        simp at h1 h2
        have hne : (n == a) = false := by
          have : n ∈ ns := List.mem_of_getElem? h1
          simp; rintro rfl; exact hn'.1 this
        simp [List.lookup, hne, ih hn'.2 h1 h2]

theorem ok_names {D : Types} {d : TyDef} (h : okShape D d = true) {t : Nat} {c : String} {fs : List (String × Ty)} (hc : d.ctors[t]? = some (c, fs)) :
    (fs.map (·.1)).Nodup ∧ "tag" ∉ fs.map (·.1) := by
  have hm : (c, fs) ∈ d.ctors := List.mem_of_getElem? hc
  unfold okShape at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.2 _ hm
  simp at this
  simpa using this

theorem field_ok {D : Types} {l : String} {d : TyDef} {t : Nat} {c : String} {fs : List (String × Ty)} {vs : List V} {js : List J}
    {i : Nat} {f : String} {τ : Ty} (hok : okShape D d = true) (_hd : D.get l = some d)
    (hc : d.ctors[t]? = some (c, fs)) (hl : RepL D (fs.map (·.2)) vs js) (hi : fs[i]? = some (f, τ))
    {P ρ e} (he : JEv P ρ e (build d.shape t c (fs.map (·.1)) js)) :
    ∃ v j, vs[i]? = some v ∧ JEv P ρ (fieldE d.shape i f e) j ∧ Rep D τ v j ∧ js[i]? = some j := by
  have ⟨hn, htag⟩ := ok_names hok hc
  obtain ⟨v, j, hv, hj, hr⟩ := hl.get (i := i) (t := τ) (by simp [hi])
  refine ⟨v, j, hv, ?_, hr, hj⟩
  have hfi : (fs.map (·.1))[i]? = some f := by simp [hi]
  have hm : (c, fs) ∈ d.ctors := List.mem_of_getElem? hc
  unfold okShape at hok
  simp only [Bool.and_eq_true] at hok
  have hs := hok.2
  cases hh : d.shape <;> rw [hh] at he hs <;> simp only [fieldE, build] at he ⊢
  · -- bool: no fields
    simp [boolDef] at hs
    rw [hs] at hc
    match t, hc with
    | 0, hc => simp at hc; rw [hc.2] at hi; simp at hi
    | 1, hc => simp at hc; rw [hc.2] at hi; simp at hi
    | t + 2, hc => simp at hc
  · -- opt
    match hcs : d.ctors, hs with
    | [(_, []), (_, [(_, t')])], _ =>
      rw [hcs] at hc
      match t, hc with
      | 0, hc => simp at hc; rw [hc.2] at hi; simp at hi
      | 1, hc =>
        simp at hc; rw [← hc.2] at hi
        match i, hi, hj with
        | 0, hi, hj =>
          cases js with
          | nil => simp at hj
          | cons a r => simp at hj; subst hj; simpa [List.headD] using he
        | i + 1, hi, _ => simp at hi
      | t + 2, hc => simp at hc
  · -- nul
    have : (fs.map (·.1)).isEmpty = false := by
      cases fs with
      | nil => simp at hi
      | cons _ _ => rfl
    rw [this] at he
    exact .mem he (lookup_zip hn hfi hj)
  · exact .idx he hj
  · have : fs = [] := by
      have := List.all_eq_true.mp hs _ hm
      simpa using this
    subst this; simp at hi
  · exact .mem he (lookup_zip hn hfi hj)
  · refine .mem he ?_
    have hne : (f == "tag") = false := by
      simp; rintro rfl; exact htag (List.mem_of_getElem? hfi)
    simp [List.lookup, hne, lookup_zip hn hfi hj]

/-- The constructors' names are different. -/
theorem name_inj {D : Types} {d : TyDef} (h : okShape D d = true) {s t : Nat} {c c' : String} {fs fs' : List (String × Ty)} (h1 : d.ctors[s]? = some (c, fs))
    (h2 : d.ctors[t]? = some (c', fs')) : c = c' ↔ s = t := by
  unfold okShape at h
  simp only [Bool.and_eq_true] at h
  have hn : (d.ctors.map (·.1)).Nodup := by simpa using h.1.1
  constructor
  · rintro rfl
    have a : (d.ctors.map (·.1))[s]? = some c := by simp [h1]
    have b : (d.ctors.map (·.1))[t]? = some c := by simp [h2]
    have hs : s < (d.ctors.map (·.1)).length := (List.getElem?_eq_some_iff.mp a).1
    exact (List.Nodup.getElem?_inj hs hn).mp (a.trans b.symm)
  · rintro rfl; rw [h1] at h2; cases h2; rfl

theorem first_ok [LangOK] {D : Types} {l : String} {d : TyDef} {t : Nat} {c : String} {fs : List (String × Ty)} {vs : List V} {js : List J}
    {c0 : String} {fs0 : List (String × Ty)} {c1 : String} {fs1 : List (String × Ty)} {k : JE} (hD : WF D) (hd : D.get l = some d)
    (hc : d.ctors[t]? = some (c, fs)) (hl : RepL D (fs.map (·.2)) vs js) (hcs : d.ctors = [(c0, fs0), (c1, fs1)])
    {P ρ e} (he : JEv P ρ e (build d.shape t c (fs.map (·.1)) js)) (hk : isFirst d.shape c0 e = some k)
    (mkNot_ok : ∀ {b}, JEv P ρ e (.bool b) → JEv P ρ (mkNot e) (.bool !b)) :
    JEv P ρ k (.bool (t == 0)) := by
  have hok := hD l d hd
  have h0 : d.ctors[0]? = some (c0, fs0) := by simp [hcs]
  have hinj := name_inj hok hc h0
  have ht : t = 0 ∨ t = 1 := by
    have := (List.getElem?_eq_some_iff.mp hc).1
    rw [hcs] at this; simp at this; omega
  have hs := hok
  unfold okShape at hs
  simp only [Bool.and_eq_true] at hs
  have hs := hs.2
  cases hh : d.shape <;> rw [hh] at he hs hk <;> simp only [isFirst, build, Option.some.injEq, reduceCtorEq] at he hk
  · subst hk
    have := mkNot_ok he
    rcases ht with rfl | rfl <;> simpa using this
  · subst hk
    have hn := JEv.isNull he
    rw [hcs] at hs hc
    match fs0, fs1, hs with
    | [], [(_, t')], hs =>
      rcases ht with rfl | rfl
      · simp at hc; obtain ⟨rfl, rfl⟩ := hc
        cases hl; simpa [List.headD, J.isNull] using hn
      · simp at hc; obtain ⟨rfl, rfl⟩ := hc
        cases hl with
        | cons h1 h2 =>
          cases h2
          rename_i j
          have : j.isNull = false := by
            cases h1 with
            | data a b c' =>
              simp only at hs
              rw [typeAt_eq, a] at hs
              simp only at hs
              exact nonnull a (by simpa using hs) (.data a b c')
            | nat => exact LangOK.nat_null _
            | int => exact LangOK.int_null _
            | u _ => exact LangOK.u_null _ _
            | _ => rfl
          simpa [List.headD, this] using hn
  · subst hk
    have hn := JEv.isNull he
    rw [hcs] at hs hc
    match fs0, fs1, hs with
    | [], _ :: _, hs =>
      rcases ht with rfl | rfl
      · simp at hc; obtain ⟨rfl, rfl⟩ := hc; simpa [J.isNull] using hn
      · simp at hc; obtain ⟨rfl, rfl⟩ := hc; simpa [J.isNull] using hn
  · subst hk
    have := JEv.eqs (s := c0) he
    rw [show decide (c = c0) = (t == 0) by rw [Bool.eq_iff_iff]; simp [hinj]] at this
    exact this
  · subst hk
    have := JEv.eqs (s := c0) (JEv.mem (f := "tag") (w := .str c) he (by simp [List.lookup]))
    rw [show decide (c = c0) = (t == 0) by rw [Bool.eq_iff_iff]; simp [hinj]] at this
    exact this

theorem changed_sub {l x : String} : ∀ {i0 es ns js}, ((changed l x i0 es ns js).map (·.1)).Sublist ns := by
  intro i0 es ns
  induction ns generalizing i0 es with
  | nil => intro js; cases es <;> simp [changed]
  | cons n ns ih =>
    intro js
    cases es with
    | nil => simp [changed]
    | cons e es => cases js with
      | nil => simp [changed]
      | cons j js => simp only [changed]; split
                     · exact .cons _ ih
                     · exact .cons_cons _ ih
theorem has_changed {l x : String} {ns os i0 es js} (hn : ns.Nodup) (h : ns.length = os.length) :
    Has (ns.zip os) ((changed l x i0 es ns js).map (·.1)) := by
  have e : (ns.zip os).map (·.1) = ns := List.map_fst_zip (by omega)
  exact ⟨by rw [e]; exact hn, changed_sub.nodup hn, fun f hf => by rw [e]; exact changed_sub.subset hf⟩

/-- What `copyOf` writes: the other value with the changed fields is the whole value. -/
theorem override_ok {l x : String} {ns : List String} {os ws : List J} {es : List E} {js : List JE} (hn : ns.Nodup)
    (h1 : ns.length = os.length) (h2 : ns.length = ws.length) (h3 : ns.length = es.length) (h4 : ns.length = js.length) :
    ∀ {P ρ}, JEvs P ρ js ws → ∀ i0, (∀ (i : Nat) (e : E), es[i]? = some e → isFieldOf l x (i0 + i) e = true → os[i]? = ws[i]?) →
    ∃ ws', JEvs P ρ ((changed l x i0 es ns js).map (·.2)) ws' ∧
      (∀ n, n ∉ ns → (((changed l x i0 es ns js).map (·.1)).zip ws').lookup n = none) ∧
      override (ns.zip os) (((changed l x i0 es ns js).map (·.1)).zip ws') = ns.zip ws := by
  induction ns generalizing os ws es js with
  | nil =>
    intro P ρ _ i0 _
    have e : changed l x i0 es [] js = [] := by cases es <;> simp [changed]
    rw [e]
    exact ⟨[], .nil, fun _ _ => rfl, rfl⟩
  | cons n ns ih =>
    intro P ρ hj i0 hsame
    obtain ⟨o, os, rfl⟩ := List.exists_cons_of_length_eq_add_one (by simpa using h1.symm : os.length = ns.length + 1)
    obtain ⟨w, ws, rfl⟩ := List.exists_cons_of_length_eq_add_one (by simpa using h2.symm : ws.length = ns.length + 1)
    obtain ⟨e, es, rfl⟩ := List.exists_cons_of_length_eq_add_one (by simpa using h3.symm : es.length = ns.length + 1)
    obtain ⟨j, js, rfl⟩ := List.exists_cons_of_length_eq_add_one (by simpa using h4.symm : js.length = ns.length + 1)
    cases hj with
    | cons hj1 hj2 =>
    have hn' := List.nodup_cons.mp hn
    obtain ⟨ws', a, b, c⟩ := ih hn'.2 (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4) hj2 (i0 + 1)
      (by intro i e' he' hf; have := hsame (i + 1) e' (by simpa using he') (by rw [← hf]; congr 1; omega); simpa using this)
    simp only [changed]
    split
    · rename_i hf
      have : o = w := by simpa using hsame 0 e rfl (by simpa using hf)
      subst this
      refine ⟨ws', a, fun m hm => b m (fun h => hm (List.mem_cons_of_mem _ h)), ?_⟩
      simp only [List.zip_cons_cons, override, List.map_cons, b n hn'.1, Option.getD_none]
      exact congrArg _ c
    · refine ⟨w :: ws', .cons hj1 a, ?_, ?_⟩
      · intro m hm
        have hne : (m == n) = false := by simp; rintro rfl; exact hm List.mem_cons_self
        simp [List.lookup, hne, b m (fun h => hm (List.mem_cons_of_mem _ h))]
      · simp only [List.map_cons, List.zip_cons_cons, override, List.lookup, beq_self_eq_true, Option.getD_some]
        refine congrArg _ (Eq.trans ?_ c)
        apply List.map_congr_left
        intro p hp
        have : p.1 ∈ ns := (List.of_mem_zip hp).1
        have hne : (p.1 == n) = false := by simp; rintro h; exact hn'.1 (h ▸ this)
        simp [hne]

end Leanto.Verification.ToJS
