import Leanto.Backend.Flow.StmtProof
/-!
# Functions

`fn_ok`: what `fn` writes gives what the function of the proved tree gives.
-/
namespace Leanto.Backend.Flow
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Tree

variable {V : Type} {L : Side V} {N : Names} {c : Cx} {ρ : JEnv} {σ σ1 : Env V} {T : Ty} {w : J} {v : V}

/-- What a function is written with: `c` has the names and the types of all its variables. -/
structure Base (L : Side V) (c : Cx) : Prop where
  fixed : Cx.fixed c = L.cx
  fit : Fit L c.vars
  taken : L.own → (∀ y, L.R y → y ∈ c.taken) ∧ ∀ x y t, c.vars.lookup x = some (y, t) → y ∈ c.taken
  unset : c.unset = []
  facts : c.facts = []
  nots : c.nots = []
inductive Sames (L : Side V) : List Ty → List J → List V → Prop where
  | nil : Sames L [] [] []
  | cons {t ts w ws v vs} : L.Same t w v → Sames L ts ws vs → Sames L (t :: ts) (w :: ws) (v :: vs)
theorem Sames.len {ts ws vs} (h : Sames L ts ws vs) : ts.length = ws.length ∧ vs.length = ws.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

/-! ## Parameters -/

/-- The names that the parameters have. -/
theorem names_ok : ∀ {xs ps : List String}, xs.mapM (fun x => (N.lookup x).map (·.1)) = some ps → ps.length = xs.length ∧ ∀ y ∈ ps, ∃ x ∈ xs, ∃ t, N.lookup x = some (y, t)
  | [], ps, h => by cases h; exact ⟨rfl, nofun⟩
  | x :: xs, ps, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨a, b⟩ := names_ok h2
    obtain ⟨⟨y', t⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
    refine ⟨by simp [a], fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨x, .head _, t, h3⟩
    · obtain ⟨x', hx, t', e⟩ := b z hz; exact ⟨x', .tail _ hx, t', e⟩
theorem names_apart (hF : Fit L N) : ∀ {xs ps : List String}, xs.Nodup → xs.mapM (fun x => (N.lookup x).map (·.1)) = some ps → ps.Nodup
  | [], ps, _, h => by cases h; exact .nil
  | x :: xs, ps, hn, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨⟨y', t⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    refine List.nodup_cons.2 ⟨fun hy => ?_, names_apart hF n2 h2⟩
    obtain ⟨x', hx, t', e⟩ := (names_ok h2).2 _ hy
    exact n1 (hF.apart _ _ _ _ _ h3 e ▸ hx)
/-- Each parameter's name, type and values. -/
theorem params_at : ∀ {xs ps : List String} {ts : List Ty} {ws vs}, xs.mapM (fun x => (N.lookup x).map (·.1)) = some ps → Sames L ts ws vs →
    ∀ x y t, (xs.zip (ps.zip ts)).lookup x = some (y, t) → (∃ t', N.lookup x = some (y, t')) ∧ y ∈ ps ∧ ∀ w, (xs.zip ws).lookup x = some w → ∃ v, (y, v) ∈ ps.zip vs ∧ L.Same t w v
  | [], _, _, _, _, _, _ => nofun
  | a :: xs, ps, _, _, _, h, hv => by
    rw [List.mapM_cons] at h
    obtain ⟨b, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ps, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨⟨b, t0⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
    cases hv with
    | nil => intro x y t h; simp at h
    | cons hv hvs =>
      intro x y t h
      simp only [List.zip_cons_cons] at h ⊢
      by_cases e : x = a
      · subst e; rw [look_cons_eq] at h; cases h
        exact ⟨⟨_, h3⟩, .head _, fun w hw => by rw [look_cons_eq] at hw; cases hw; exact ⟨_, .head _, hv⟩⟩
      · rw [look_cons_ne e] at h
        obtain ⟨a1, a2, a3⟩ := params_at h2 hvs x y t h
        refine ⟨a1, .tail _ a2, fun w hw => ?_⟩
        rw [look_cons_ne e] at hw
        obtain ⟨v, b1, b2⟩ := a3 w hw; exact ⟨v, .tail _ b1, b2⟩
theorem zip_names {α β} : ∀ {a : List α} {b : List β}, a.length = b.length → (a.zip b).map (·.1) = a
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by simp only [List.zip_cons_cons, List.map_cons, zip_names (a := as) (b := bs) (by simpa using h)]
theorem params_ok (hb : Base L c) {xs ps : List String} {ts ws vs} (hn : xs.Nodup) (h : xs.mapM (fun x => (c.vars.lookup x).map (·.1)) = some ps) (hv : Sames L ts ws vs) (hl : xs.length = ws.length)
    (hσ : σ.Perm (ps.zip vs)) : At L c.vars { c with vars := xs.zip (ps.zip ts) } (xs.zip ws) σ := by
  obtain ⟨l1, l2⟩ := hv.len
  obtain ⟨hp, hpn⟩ := names_ok h
  have e1 : (xs.zip ws).map (·.1) = xs := zip_names hl
  have e2 : (σ.map (·.1)).Perm ps := (hσ.map _).trans (.of_eq (zip_names (by omega)))
  have e3 : (xs.zip (ps.zip ts)).map (·.1) = xs := zip_names (by simp; omega)
  have at' := params_at (N := c.vars) h hv
  refine ⟨hb.fixed, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, fun x y t h => (at' x y t h).1, hb.taken, fun _ x y t h => in_vnames.1 (e2.mem_iff.2 (at' x y t h).2.1), by rw [e1]; exact hn, ?_⟩
  · intro y hy
    refine look_none fun h => ?_
    obtain ⟨x, _, t, e⟩ := hpn y (e2.mem_iff.1 h); exact hb.fit.clear _ _ _ e hy
  · intro x y t w h _ hw
    obtain ⟨v, a, b⟩ := (at' x y t h).2.2 w hw
    exact ⟨v, lookup_of_mem (e2.nodup_iff.2 (names_apart hb.fit hn ‹_›)) (hσ.mem_iff.2 a), b⟩
  · intro p t k y hm; exact absurd hm (by rw [show ({ c with vars := xs.zip (ps.zip ts) } : Cx).facts = [] from hb.facts]; nofun)
  · intro p t k hm; exact absurd hm (by rw [show ({ c with vars := xs.zip (ps.zip ts) } : Cx).nots = [] from hb.nots]; nofun)
  · intro p t k y hm; exact absurd hm (by rw [show ({ c with vars := xs.zip (ps.zip ts) } : Cx).facts = [] from hb.facts]; nofun)
  · intro p t k y hm; exact absurd hm (by rw [show ({ c with vars := xs.zip (ps.zip ts) } : Cx).facts = [] from hb.facts]; nofun)
  · intro x hx; rw [e1] at hx; unfold Cx.has; rw [Bool.or_eq_true]; exact .inl (in_vnames.1 (by rw [e3]; exact hx))

/-! ## Bodies -/

variable [Verification.Lang] [JHost] {K : Calls} {ex : Nat → Write} {how : How} {b : List S}

/-- `Go σ b v`: `b`, over and over from `σ`, gives `v`. -/
structure Loops (L : Side V) (Go : Env V → List S → V → Prop) : Prop where
  done : ∀ {σ b v}, L.Run σ b (.ret v) → Go σ b v
  again : ∀ {σ σ1 b r c A ρ}, L.Run σ b r → r = .next σ1 ∨ r = .cont σ1 → (∀ y, L.R y → σ1.lookup y = none) → Grew L c A ρ σ σ1 → ∃ σ2, Swap L c A ρ σ σ1 σ2 ∧ ∀ v, Go σ2 b v → Go σ b v
  run : ∀ {σ b v}, Go σ b v → L.Run σ [.loop b] (.ret v)

theorem loop_ok {Go} (hL : Loops L Go) {E : Write → Prop} (hE : ∀ n, WriteOk L N K (ex n)) (hX : ∀ n, E (ex n)) (hH : HowOk L N K T E how) (hF : Fit L N) {n body} (h : sts ex how n N T c true body = some b)
    (h2 : c.facts = []) (h3 : c.nots = []) {ρ w} (hl : DLoop K ρ body w) : ∀ {σ}, At L N c ρ σ → ∃ v, Go σ b v ∧ L.Same T w v := by
  induction hl with
  | done hd =>
    intro σ hs
    obtain ⟨r, a, hr⟩ := sts_ok hE hX hH hF n _ _ _ _ _ h _ _ hs hd
    cases hr with | ret hv => exact ⟨_, hL.done a, hv⟩
  | @again ρ body ρ1 w hd _ ih =>
    intro σ hs
    obtain ⟨r, a, hr⟩ := sts_ok hE hX hH hF n _ _ _ _ _ h _ _ hs hd
    have next : ∀ σ1, (r = .next σ1 ∨ r = .cont σ1) → After L c (sets body) (fun _ => false) ρ σ ρ1 σ1 → ∃ v, Go σ b v ∧ L.Same T w v := by
      intro σ1 e hA
      have e' := (jpop hA.ext hA.once).1
      obtain ⟨σ2, ⟨p, q, g⟩, go⟩ := hL.again a e hA.clear hA.grew
      obtain ⟨v, h4, h5⟩ := ih h ((hA.pop.swap p q g).at (c1 := c) hs e'
        ⟨rfl, rfl, fun _ h => h, fun _ h => h, fun _ _ h => .inl h, fun f h => absurd h (by rw [h2]; nofun), fun f h => absurd h (by rw [h3]; nofun)⟩)
      exact ⟨v, go v h4, h5⟩
    cases hr with
    | cont hA => exact next _ (.inr rfl) hA
    | last _ hA => exact next _ (.inl rfl) hA

/-- A function, where its calls and those of its callbacks do what they should. -/
theorem fn_ok {Go} (hL : Loops L Go) {n name f ts r g} {E : Write → Prop} (hE : ∀ n, WriteOk L c.vars K (ex n)) (hX : ∀ n, E (ex n)) (hH : HowOk L c.vars K r E how) (hB : Base L c) (h : fn ex how n c name f ts r = some g)
    (hn : f.params.Nodup) {ws vs w} (hv : Sames L ts ws vs) (hr : DRuns K f ws w) :
    g.params.length = vs.length ∧ ∀ σ, σ.Perm ((g.params.map (·.1)).zip vs) → ∃ v, L.Run σ g.body (.ret v) ∧ L.Same r w v := by
  obtain ⟨hl, hr⟩ := hr
  unfold fn at h
  obtain ⟨ps, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have e : (ps.map fun y => (y, "")).map (·.1) = ps := by simp [Function.comp_def]
  refine ⟨by simp [(names_ok h1).1, hl, hv.len.2], fun σ hσ => ?_⟩
  dsimp only at hσ ⊢; rw [e] at hσ
  have hs := params_ok hB hn h1 hv hl hσ
  split at hr
  · rename_i hlp; simp only [hlp, ite_true] at h2 ⊢
    obtain ⟨v, a, hv⟩ := loop_ok hL hE hX hH hB.fit h2 hB.facts hB.nots hr hs
    exact ⟨v, hL.run a, hv⟩
  · rename_i hlp; simp only [hlp, Bool.false_eq_true, ite_false] at h2 ⊢
    obtain ⟨r, a, hr⟩ := sts_ok hE hX hH hB.fit n _ _ _ _ _ h2 _ _ hs hr
    cases hr with | ret hv => exact ⟨_, a, hv⟩

end Leanto.Backend.Flow
