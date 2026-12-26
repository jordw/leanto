import Leanto.Backend.Flow.Scope
/-!
# The proof of statements

`sts_ok`: what `sts` writes does what the statements of the proved tree do, where what a language does in its own way does (`HowOk`).
-/
namespace Leanto.Backend.Flow
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Tree
open Leanto.Backend.TypeScript (leaves)

variable [Verification.Lang] [JHost] {V : Type} {L : Side V} {how : How} {N : Names} {K : Calls} {c c' c1 cr : Cx} {ρ ρ' ρ1 : JEnv} {σ σ' σ1 : Env V} {T t u : Ty} {w : J} {v : V} {x y : String}
  {last la : Bool} {b rest : List JS} {o o1 : Out} {a a' ss more : List S} {r : Ctl V}

/-- `ss` does what `b` does, where the variables of the proved tree are `ρ`. -/
def Right (L : Side V) (N : Names) (K : Calls) (T : Ty) (c : Cx) (last : Bool) (b : List JS) (ρ : JEnv) (ss : List S) : Prop :=
  ∀ σ o, At L N c ρ σ → DSs K ρ b o → ∃ r, L.Run σ ss r ∧ Ok L T last c (sets b) (giving · b) ρ σ o r
def GoOk (L : Side V) (N : Names) (K : Calls) (T : Ty) (go : Go) : Prop := ∀ c last b ss ρ, go c last b = some ss → Right L N K T c last b ρ ss
/-- What is written of an expression gives what it gives, after what goes before it, which leaves what is known as it is. -/
def WriteOk (L : Side V) (N : Names) (K : Calls) (ex : Write) : Prop :=
  ∀ {c sure t e l p x ρ σ w}, ex c sure t e = some (l, p, x) → At L N c ρ σ → DEv K ρ e w →
    ∃ σ' v, L.Run σ p (.next σ') ∧ (∀ y ∈ c.taken, y ∈ l) ∧ (∀ y, Held c y → σ'.lookup y = σ.lookup y) ∧ (∀ y, L.R y → σ'.lookup y = none) ∧
      (L.own → ∃ E, σ'.map (·.1) = E ++ σ.map (·.1) ∧ ∀ y ∈ E, y ∉ c.taken) ∧ (sure = false → l = c.taken ∧ p = []) ∧ L.Ev σ' x v ∧ L.Same t w v

/-! ## What is asked of a language -/

/-- What is done to the proved tree first changes nothing that is asked of it. -/
structure BeforeOk (L : Side V) (N : Names) (K : Calls) (f : Cx → List JS → Option (List JS)) : Prop where
  nil : ∀ c, f c [] = none
  ok : ∀ {c ss ss' ρ σ o}, f c ss = some ss' → At L N c ρ σ → DSs K ρ ss o → ∃ o', DSs K ρ ss' o' ∧
    ∀ {T last r}, Ok L T last c (sets ss') (giving · ss') ρ σ o' r → Ok L T last c (sets ss) (giving · ss) ρ σ o r
/-- `E`: what the language knows of how its expressions are written. -/
structure HowOk (L : Side V) (N : Names) (K : Calls) (T : Ty) (E : Write → Prop) (how : How) : Prop where
  before : BeforeOk L N K how.before
  given : ∀ {σ t x w v}, L.Ev σ x v → L.Same t w v → L.Ev σ (how.given t x) v
  ret : ∀ {σ t x w v}, L.Ev σ x v → L.Same t w v → L.Run σ [.ret x] (.ret v)
  set : ∀ {σ y t x w v}, L.Ev σ x v → L.Same t w v → (L.own → (σ.lookup y).isSome) → ∃ σ', L.Run σ (how.set y x) (.next σ') ∧ σ'.lookup y = some v ∧ (∀ z, z ≠ y → σ'.lookup z = σ.lookup z) ∧ (L.own → σ'.map (·.1) = σ.map (·.1))
  first : ∀ {σ y t x w v more ss last c S G ρ o r}, how.first y t x more = some ss → ¬ L.R y → ¬ Held c y → L.Ev σ x v → L.Same t w v → L.Run ((y, v) :: σ) more r →
    Ok L T last c S G ρ σ o r → ∃ r', L.Run σ ss r' ∧ Ok L T last c S G ρ σ o r'
  decl : ∀ {go c last x y u t b ss ρ σ o}, GoOk L N K T go → how.decl go c last x y u b = some ss → c.has x ≠ true → N.lookup x = some (y, t) → At L N c ρ σ → DSs K ρ (.decl x u :: b) o →
    ∃ r, L.Run σ ss r ∧ Ok L T last c (sets (.decl x u :: b)) (giving · (.decl x u :: b)) ρ σ o r
  seq : ∀ {c a more ss σ last S G ρ o r}, how.seq c a more = some ss → L.Run σ a r → Ok L T last c S G ρ σ o r → ∃ a' r', ss = a' ++ more ∧ L.Run σ a' r' ∧ Ok L T last c S G ρ σ o r'
  within : ∀ {ex go c last qs b ss ρ}, E ex → GoOk L N K T go → how.within ex go c last qs b = some ss → (∀ p ∈ qs, DEv K ρ p.2 (.bool p.1)) → Right L N K T c last b ρ ss
  test : ∀ {ex go c last q a a' b' l s ρ σ tt o}, E ex → GoOk L N K T go → how.test ex go c last q a a' = some (l, s) → (last = true → how.inner = true) → (tt = false → Right L N K T c last b' ρ a') →
    At L N c ρ σ → DEv K ρ q (.bool tt) → DSs K ρ (if tt then a else b') o → (∀ y ∈ c.taken, y ∈ l) ∧ ∃ r, L.Run σ s r ∧ Ok L T last c (sets (if tt then a else b')) (giving · (if tt then a else b')) ρ σ o r
  switch : ∀ {ex go c last k cs d rest ss ρ σ o}, E ex → GoOk L N K T go → (∀ c last ss, go c last [] = some ss → ss = []) → how.switch ex go c last k cs d rest = some ss → At L N c ρ σ → DSs K ρ (.switch k cs d :: rest) o →
    ∃ r, L.Run σ ss r ∧ Ok L T last c (sets (.switch k cs d :: rest)) (giving · (.switch k cs d :: rest)) ρ σ o r

/-! ## After a statement -/

omit [Verification.Lang] [JHost] in
theorem not_has (h : ¬ c.has x = true) : c.vars.lookup x = none ∧ c.unset.contains x = false := by
  unfold Cx.has at h; simpa only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using h
omit [Verification.Lang] [JHost] in
theorem forget_unset {z} (h : z ≠ x) : (c.forget x).unset.contains z = c.unset.contains z := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; show z ∈ c.unset.filter (· != x) ↔ _
  rw [List.mem_filter]; simp [h]
theorem right_nil : Right L N K T c last [] ρ [] := fun _ _ hs hd => by cases hd; exact ⟨_, L.nil, .next (.refl hs fun _ h => by simp [giving] at h)⟩
theorem past_less {s : JS} {l : List String} (hl : ∀ y ∈ c.taken, y ∈ l) (hb : DSel K ρ s b) : Less c (Cx.past { c with taken := l } s) (sets b) (giving · b) where
  fixed := rfl
  vars := rfl
  taken := hl
  has := fun _ => past_has
  unset := fun x hx h => by
    cases hc : c.unset.contains x with
    | false => exact .inl rfl
    | true =>
      refine .inr (dsel_giving hb ?_)
      cases hg : giving1 x s with
      | true => rfl
      | false => rw [show (Cx.past { c with taken := l } s).unset.contains x = true from List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.contains_iff_mem.1 hc, by simp [hg]⟩)] at h; cases h
  facts := fun f hf => ⟨(List.mem_filter.1 hf).1, fun x hx hm => past_other (List.mem_filter.1 hf).2 hx (dsel_sets hb x hm)⟩
  nots := fun f hf => ⟨(List.mem_filter.1 hf).1, fun x hx hm => past_other (List.mem_filter.1 hf).2 hx (dsel_sets hb x hm)⟩
/-- `s`, in a scope of its own in the proved tree, and `rest`, where no more is known than in `cr`. -/
theorem sub_ok {s : JS} {b0 : List JS} (hs : At L N c ρ σ) (hb : DSel K ρ s b0) (hj : Joins K ρ rest o1 o)
    (hf : ∃ r, L.Run σ a r ∧ Ok L T la c (sets b0) (giving · b0) ρ σ o1 r) (hl : la = true → last = true ∧ more = [])
    (hR : ∀ ρ', o1 = .next ρ' → Less c cr (sets b0) (giving · b0) ∧ (∀ p t k y, (p, t, k, some y) ∈ c.facts → (∀ x, p.getLast? = some x → x ∉ sets (s :: rest)) → (p, t, k, some y) ∈ cr.facts) ∧
      (∀ x, c.unset.contains x = false → cr.unset.contains x = false) ∧ ∀ x, (c.vars.lookup x).isSome → giving1 x s = true → cr.unset.contains x = false)
    (hm : ∀ ρ', o1 = .next ρ' → (Verification.pop ρ ρ').map (·.1) = ρ.map (·.1) → Right L N K T cr last rest (Verification.pop ρ ρ') more) :
    ∃ r, L.Run σ (a ++ more) r ∧ Ok L T last c (sets (s :: rest)) (giving · (s :: rest)) ρ σ o r := by
  have sub : ∀ x ∈ sets b0, x ∈ sets (s :: rest) := fun x hx => by simp only [sets, List.mem_append]; exact .inl (dsel_sets hb x hx)
  have same : ∀ S, Under L c c S ρ σ ρ σ := fun _ => ⟨⟨[], rfl⟩, fun _ _ _ => rfl, fun _ _ h => h, fun _ _ _ _ h _ => ⟨h, rfl⟩, fun _ _ h => h, .refl⟩
  obtain ⟨r, h1, h2⟩ := hf
  cases hj with
  | ret => cases h2 with | ret h2 => exact ⟨_, L.stop h1 nofun, .ret h2⟩
  | cont =>
    cases h2 with
    | cont h2 => exact ⟨_, L.stop h1 nofun, .cont (h2.pop.back (same _) (fun x _ => sub x) fun _ _ => nofun)⟩
    | last e h2 => obtain ⟨e1, rfl⟩ := hl e; exact ⟨_, by rw [List.append_nil]; exact h1, .last e1 (h2.pop.back (same _) (fun x _ => sub x) fun _ _ => nofun)⟩
  | next h' =>
    cases h2 with | next h2 =>
    have h3 := h2.pop
    have e := (jpop h2.ext h2.once).1
    obtain ⟨q1, q2, q3, q4⟩ := hR _ rfl
    obtain ⟨r, h4, h5⟩ := hm _ rfl e _ _ (h3.at hs e q1) h'
    have ne : ∀ {x}, x ∉ sets (s :: rest) → x ∉ sets b0 := fun h m => h (sub _ m)
    refine ⟨r, L.app h1 h4, h5.back ⟨⟨[], by rw [e]; rfl⟩, fun x hx hn => h3.same x hx (ne hn), fun _ _ h => by rw [q1.vars]; exact h, ?_, fun x _ => q3 x, ?_⟩
      (fun x _ h => by simp only [sets, List.mem_append]; exact .inr h) fun x hx h => ?_⟩
    · rintro p t k y m ⟨x, hx, hp, hn⟩
      exact ⟨q2 p t k y m fun z hz => by rw [hp] at hz; cases hz; exact hn, h3.still p t k y m ⟨x, hx, hp, ne hn⟩⟩
    · exact fun o => (h3.grew o).imp fun _ a => ⟨a.1, fun y hy => ⟨fun hk => (a.2 y hy).1 (hk.imp id fun ⟨p, t, k, m, x, hx, hp, hn⟩ => ⟨p, t, k, m, x, hx, hp, ne hn⟩), (a.2 y hy).2⟩⟩
    · exact (giving_tail h).elim (fun h => .inl (q4 x hx h.2)) .inr
/-- After `s`, which isn't known more of than that it has been. -/
theorem past_ok {s : JS} {b0 : List JS} {l : List String} (ht : ∀ y ∈ c.taken, y ∈ l) (hs : At L N c ρ σ) (hb : DSel K ρ s b0) (hj : Joins K ρ rest o1 o)
    (hf : ∃ r, L.Run σ a r ∧ Ok L T la c (sets b0) (giving · b0) ρ σ o1 r) (hl : la = true → last = true ∧ more = [])
    (hm : ∀ ρ', ρ'.map (·.1) = ρ.map (·.1) → Right L N K T (Cx.past { c with taken := l } s) last rest ρ' more) : ∃ r, L.Run σ (a ++ more) r ∧ Ok L T last c (sets (s :: rest)) (giving · (s :: rest)) ρ σ o r := by
  refine sub_ok hs hb hj hf hl (fun _ _ => ⟨past_less ht hb, fun p t k y m h => List.mem_filter.2 ⟨m, ?_⟩, fun x h => ?_, fun x hx h => past_unset (c := { c with taken := l }) hx (.inr h)⟩) fun _ _ e => hm _ e
  · simp only [Bool.not_eq_true', List.any_eq_false]
    exact fun x hx e => h x (eq_of_beq e) (by simp only [sets, List.mem_append]; exact .inl hx)
  · cases hc : (Cx.past { c with taken := l } s).unset.contains x with
    | false => rfl
    | true => rw [List.contains_iff_mem.2 (List.mem_filter.1 (List.contains_iff_mem.1 hc)).1] at h; cases h
omit [Verification.Lang] [JHost] in
theorem At.used (hs : At L N c ρ σ) (o : L.own) (h : Held c y) : y ∈ c.taken := by
  rcases h with ⟨x, t, h⟩ | ⟨p, t, k, h⟩
  · obtain ⟨_, h⟩ := hs.names _ _ _ h; exact (hs.taken o).2 _ _ _ h
  · exact (hs.still _ _ _ _ h).1
omit [Verification.Lang] [JHost] in
theorem At.grew {S} (hs : At L N c ρ σ) (h : L.own → ∃ E, σ'.map (·.1) = E ++ σ.map (·.1) ∧ ∀ y ∈ E, y ∉ c.taken) : Grew L c S ρ σ σ' := fun o =>
  (h o).imp fun _ a => ⟨a.1, fun y hy => ⟨fun hk => a.2 y hy (hs.used o hk.held), fun hr => a.2 y hy ((hs.taken o).1 y hr)⟩⟩
/-- An expression is worked out first. -/
theorem wrote {ex : Write} {e : JE} {l p s} (hx : WriteOk L N K ex) (h : ex c true t e = some (l, p, s)) (hs : At L N c ρ σ) (he : DEv K ρ e w) :
    ∃ σ1 v, At L N { c with taken := l } ρ σ1 ∧ (∀ y ∈ c.taken, y ∈ l) ∧ L.Ev σ1 s v ∧ L.Same t w v ∧ L.Run σ p (.next σ1) ∧
      ∀ {ss T last S G o}, (∃ r, L.Run σ1 ss r ∧ Ok L T last c S G ρ σ1 o r) → ∃ r, L.Run σ (p ++ ss) r ∧ Ok L T last c S G ρ σ o r := by
  obtain ⟨σ1, v, a, b, d, e, g, _, f, i⟩ := hx h hs he
  exact ⟨σ1, v, hs.more b d e, b, f, i, a, fun ⟨r, h1, h2⟩ => ⟨r, L.app a h1, h2.same rfl rfl (fun _ h => h) d (hs.grew g)⟩⟩
omit [Verification.Lang] [JHost] in
theorem fresh_name (hF : Fit L N) (hs : At L N c ρ σ) (hy : N.lookup x = some (y, t)) (hx : c.has x ≠ true) : ¬ Held c y := by
  rintro (⟨x', t', h⟩ | ⟨p, t', k, h⟩)
  · obtain ⟨t'', h'⟩ := hs.names _ _ _ h
    cases hF.apart _ _ _ _ _ h' hy; rw [(not_has hx).1] at h; cases h
  · exact (hs.still _ _ _ _ h).2 _ _ hy
/-- A variable gets a value first. -/
theorem put_ok (hs : At L N c ρ σ) {s : JS} (hF : Fit L N) (hN : ∃ t', N.lookup x = some (y, t')) (hl : ∀ z, z ≠ x → ρ1.lookup z = ρ.lookup z)
    (he : ∃ E, ρ1.map (·.1) = E ++ ρ.map (·.1)) (h1 : (ρ1.map (·.1)).Nodup) (h2 : ∀ z ∈ ρ1.map (·.1), z = x ∨ z ∈ ρ.map (·.1)) (hw : Cx.fixed c1 = Cx.fixed c)
    (hf : c1.facts = (c.forget x).facts) (hn : c1.nots = (c.forget x).nots) (ht : ∀ z ∈ c.taken, z ∈ c1.taken) (hv : ∀ z, z ≠ x → c1.vars.lookup z = c.vars.lookup z)
    (hx : c1.vars.lookup x = some (y, t)) (hu : ∀ z, z ≠ x → c1.unset.contains z = c.unset.contains z) (hval : c1.unset.contains x = false → ∀ w, ρ1.lookup x = some w → L.Same t w v)
    (hS : (c.vars.lookup x).isSome → x ∈ sets1 s ∧ c1.unset.contains x = false ∧ c.vars.lookup x = some (y, t)) (hS' : x ∈ ρ.map (·.1) → x ∈ sets1 s) (hg : ∀ z, z ≠ x → giving1 z s = true → c.unset.contains z = false)
    (hy : c1.unset.contains x = false ∨ L.own → σ1.lookup y = some v) (ho : ∀ z, z ≠ y → σ1.lookup z = σ.lookup z) (hgr : ∀ S, Grew L c S ρ σ σ1) (hd : DSs K ρ1 rest o) (hm : Right L N K T c1 last rest ρ1 more) :
    ∃ r, L.Run σ1 more r ∧ Ok L T last c (sets (s :: rest)) (giving · (s :: rest)) ρ σ o r := by
  obtain ⟨r, a, b⟩ := hm _ _ (hs.put hF hN hl h1 h2 hw hf hn ht hv hx hu hy ho hval) hd
  refine ⟨r, a, b.back ⟨he, fun z hz h => hl z ?_, fun z p h => ?_, ?_, fun z hz h => ?_, hgr _⟩ (fun z hz h => ?_) fun z hz h => ?_⟩
  · rintro rfl; exact h (by simp only [sets, List.mem_append]; exact .inl (hS' hz))
  · by_cases e : z = x
    · subst e; rw [(hS (by rw [h]; rfl)).2.2] at h; cases h; exact hx
    · rw [hv z e]; exact h
  · rintro p t' k z m ⟨r, hr, hp, hq⟩
    obtain ⟨tx, hN⟩ := hN
    refine ⟨?_, ho z fun e => (hs.still _ _ _ _ m).2 x tx (e ▸ hN)⟩
    rw [hf]; refine List.mem_filter.2 ⟨m, ?_⟩
    simp only [hp, bne_iff_ne, ne_eq, Option.some.injEq]
    rintro rfl; exact hq (by simp only [sets, List.mem_append]; exact .inl (hS' hr))
  · by_cases e : z = x
    · subst e; exact (hS hz).2.1
    · rw [hu z e]; exact h
  · simp only [sets, List.mem_append]; exact .inr h
  · by_cases e : z = x
    · subst e; exact .inl (hS hz).2.1
    · rcases giving_tail h with ⟨_, h⟩ | h
      · rw [hu z e]; exact .inl (hg z e h)
      · exact .inr h
/-- A new variable, with a value where it has one. -/
theorem new_ok (hs : At L N c ρ σ) (hF : Fit L N) {s : JS} {j : J} (hy : N.lookup x = some (y, u)) (hx : c.has x ≠ true) (ho : c1.unset.contains x = false ∨ L.own → σ1.lookup y = some v) (hr : ∀ z, z ≠ y → σ1.lookup z = σ.lookup z)
    (hgr : L.own → σ1.map (·.1) = y :: σ.map (·.1)) (hw : Cx.fixed c1 = Cx.fixed c) (hf : c1.facts = (c.forget x).facts) (hn : c1.nots = (c.forget x).nots) (ht : ∀ z ∈ c.taken, z ∈ c1.taken) (hv : c1.vars = (x, y, t) :: c.vars)
    (hu : ∀ z, z ≠ x → c1.unset.contains z = c.unset.contains z) (hval : c1.unset.contains x = false → L.Same t j v) (hg : ∀ z, giving1 z s = false)
    (hd : DSs K ((x, j) :: ρ) rest o) (hm : Right L N K T c1 last rest ((x, j) :: ρ) more) : ∃ r, L.Run σ1 more r ∧ Ok L T last c (sets (s :: rest)) (giving · (s :: rest)) ρ σ o r := by
  have hnew : x ∉ ρ.map (·.1) := fun h => hx (hs.only x h)
  exact put_ok (x := x) (y := y) (t := t) hs hF ⟨u, hy⟩ (fun z hz => look_cons_ne hz) ⟨[x], rfl⟩ (List.nodup_cons.2 ⟨hnew, hs.once⟩) (fun z hz => by simpa using hz) hw hf hn ht
    (fun z hz => by rw [hv]; exact look_cons_ne hz) (by rw [hv]; exact look_cons_eq) hu (fun h w' e => by rw [look_cons_eq] at e; cases e; exact hval h) (fun h => by rw [(not_has hx).1] at h; cases h)
    (fun h => absurd h hnew) (fun z _ h => by rw [hg] at h; cases h) ho hr
    (fun _ o => ⟨[y], hgr o, fun z hz => by cases List.mem_singleton.1 hz; exact ⟨fun h => fresh_name hF hs hy hx h.held, hF.clear _ _ _ hy⟩⟩) hd hm

/-! ## All -/

theorem sts_nil {ex : Nat → Write} (hH : BeforeOk L N K how.before) {n} (h : sts ex how n N T c last [] = some ss) : ss = [] := by
  cases n with
  | zero => cases h
  | succ n => simp only [sts, hH.nil, Option.getD_none, Option.some.injEq] at h; exact h.symm

variable {ex : Nat → Write} {E : Write → Prop} (hE : ∀ n, WriteOk L N K (ex n)) (hX : ∀ n, E (ex n)) (hH : HowOk L N K T E how) (hF : Fit L N)
include hE hX hH hF
/-- **What `sts` writes for statements does what they do.** -/
theorem sts_ok : ∀ n, GoOk L N K T (sts ex how n N T)
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, c, last, b, ss, ρ, h => fun σ o hs hd => by
    have ih : GoOk L N K T (sts ex how n N T) := sts_ok n
    have lst : ∀ {b : List JS} {c' : Cx} {more : List S}, sts ex how n N T c' last b = some more → (last && b.isEmpty) = true → last = true ∧ more = [] := by
      intro b c' more hm h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨h1, rfl⟩ := h; exact ⟨h1, sts_nil hH.before hm⟩
    rw [sts] at h
    generalize hb : (how.before c b).getD b = b' at h
    suffices hg : ∀ {o}, DSs K ρ b' o → ∃ r, L.Run σ ss r ∧ Ok L T last c (sets b') (giving · b') ρ σ o r by
      cases hh : how.before c b with
      | none => rw [hh] at hb; cases hb; exact hg hd
      | some b2 =>
        rw [hh] at hb; cases hb
        obtain ⟨o', h1, h2⟩ := hH.before.ok hh hs hd
        obtain ⟨r, a, b⟩ := hg h1; exact ⟨r, a, h2 b⟩
    clear hd hb
    intro o hd
    split at h
    · cases h; exact right_nil _ _ hs hd
    · -- `const`
      rename_i x u e b
      split at h
      · cases h
      rename_i hx
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨l, p, s⟩, hs', ⟨y, t⟩, hy, more, hm, f, hf, rfl⟩ := h
      cases hd with
      | const hw hd =>
        obtain ⟨σ1, v, h1, ht, hv, sv, _, back⟩ := wrote (hE n) hs' hs hw
        refine back ?_
        obtain ⟨r, a, b⟩ := new_ok (t := u) (σ1 := (y, v) :: σ1) (c1 := { c.forget x with vars := (x, y, u) :: c.vars, taken := l }) h1 hF (s := .const x u e) hy hx (fun _ => look_cons_eq) (fun z hz => look_cons_ne hz) (fun _ => rfl) (by rfl) (by rfl) (by rfl) (fun _ h => h) (by rfl)
          (fun z hz => forget_unset hz) (fun _ => sv) (fun _ => by simp [giving1]) hd (ih _ _ _ _ _ hm)
        have b := b.same (c := c) (σ := σ1) rfl rfl (fun _ h => h) (fun _ _ => rfl) .refl
        exact hH.first hf (hF.clear _ _ _ hy) (fresh_name hF hs hy hx) (hH.given hv sv) sv a b
      | subRet h | subCont h | subNext h => cases h
    · -- `decl`
      split at h
      · cases h
      rename_i hx
      obtain ⟨⟨y, t⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
      exact hH.decl ih h hx hy hs hd
    · -- `set`
      rename_i x e b
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨y, t⟩, hy, ⟨l, p, s⟩, hs', more, hm, rfl⟩ := h
      cases hd with
      | @set _ _ _ w0 _ _ hw hd =>
        obtain ⟨σ1, v, h1, ht, hv, sv, _, back⟩ := wrote (hE n) hs' hs hw
        refine back ?_
        have hn := jset_names (ρ := ρ) (x := x) (w := w0)
        obtain ⟨σ2, g1, g2, g3, g4⟩ := hH.set (y := y) (hH.given hv sv) sv fun hb => h1.bound hb _ _ _ hy
        have hu : (c.forget x).unset.contains x = false := by simp [Cx.forget]
        obtain ⟨r, a, b⟩ := put_ok (x := x) (y := y) (t := t) (s := .set x e) (c1 := { c.forget x with taken := l }) h1 hF (h1.names _ _ _ hy) (fun z hz => by rw [jset_look, ite_eq_right hz]) ⟨[], by rw [hn]; rfl⟩ (by rw [hn]; exact hs.once)
          (fun z hz => by rw [hn] at hz; exact .inr hz) (by rfl) (by rfl) (by rfl) (fun _ h => h) (fun _ _ => by rfl) hy (fun z hz => forget_unset hz)
          (fun _ w' h => by
            rw [jset_look, ite_eq_left rfl] at h; cases hl : ρ.lookup x with
            | none => rw [hl] at h; cases h
            | some _ => rw [hl] at h; cases h; exact sv)
          (fun _ => ⟨by simp [sets1], hu, hy⟩) (fun _ => by simp [sets1]) (fun z hz h => absurd (by simpa [giving1] using h) hz) (fun _ => g2) g3 (fun _ o => ⟨[], g4 o, nofun⟩) hd (ih _ _ _ _ _ hm)
        exact ⟨r, L.app g1 a, b.same rfl rfl (fun _ h => h) (fun _ _ => rfl) .refl⟩
      | subRet h | subCont h | subNext h => cases h
    · -- `return`
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨l, p, s⟩, hs', rfl⟩ := h
      cases hd with
      | ret hw => obtain ⟨σ1, v, h1, ht, hv, sv, _, back⟩ := wrote (hE n) hs' hs hw; exact back ⟨_, hH.ret (hH.given hv sv) sv, .ret sv⟩
      | subRet h | subCont h | subNext h => cases h
    · -- `continue`
      cases h
      cases hd with
      | cont =>
        cases last
        · exact ⟨_, L.cont, .cont (.refl hs nofun)⟩
        · exact ⟨_, L.nil, .last rfl (.refl hs nofun)⟩
      | subRet h | subCont h | subNext h => cases h
    · -- a block
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, more, hm, h⟩ := h
      obtain ⟨b0, o1, hsel, h1, hj⟩ := sub_inv (by exact trivial) hd
      cases hsel
      obtain ⟨r, g, k⟩ := ih _ _ _ _ _ ha _ _ hs h1
      obtain ⟨a', r', rfl, g, k⟩ := hH.seq h g k
      exact past_ok (fun _ h => h) hs .block hj ⟨r', g, k⟩ (fun h => lst hm (by revert h; cases how.inner <;> simp)) fun _ _ => ih _ _ _ _ _ hm
    · -- `if`
      rename_i q a a' b
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a2, h2, ⟨l, s⟩, h1, more, hm, rfl⟩ := h
      obtain ⟨b0, o1, hsel, h3, hj⟩ := sub_inv (by exact trivial) hd
      have hsel0 := hsel
      cases hsel with | @ifS _ _ tt _ _ hq =>
      have hr : tt = false → Right L N K T c (how.inner && last && b.isEmpty && !a'.isEmpty) a' ρ a2 := by
        rintro rfl
        split at h2
        · rename_i e; cases h2; obtain rfl := List.isEmpty_iff.1 e; exact right_nil
        · exact hH.within (hX n) ih h2 fun p hp => by cases List.mem_singleton.1 hp; exact hq
      obtain ⟨ht, hf⟩ := hH.test (hX n) ih h1 (fun h => by revert h; cases how.inner <;> simp) hr hs hq h3
      have hb : (how.inner && last && b.isEmpty && !a'.isEmpty) = true → (last && b.isEmpty) = true ∧ a'.isEmpty = false := by cases how.inner <;> simp; try exact fun a b c => ⟨⟨a, b⟩, c⟩
      split at hm
      · rename_i hlv
        obtain ⟨hl1, he⟩ := Bool.and_eq_true_iff.1 hlv
        obtain rfl : a' = [] := List.isEmpty_iff.1 he
        have tf : ∀ {ρ'}, o1 = .next ρ' → tt = false ∧ ρ' = ρ := by
          rintro ρ' rfl
          cases tt
          · cases h3; exact ⟨rfl, rfl⟩
          · exact absurd rfl (no_next h3 hl1)
        refine sub_ok (cr := { c with taken := l }) hs hsel0 hj hf (fun h => by cases (hb h).2) (fun ρ' e => ⟨⟨rfl, rfl, ht, fun _ h => h, fun _ _ h => .inl h, fun f h => ⟨h, ?_⟩, fun f h => ⟨h, ?_⟩⟩,
          fun _ _ _ _ m _ => m, fun _ h => h, fun x _ h => by simp [giving1, giving] at h⟩) fun ρ' e _ => ?_
        · obtain ⟨rfl, _⟩ := tf e; simp [sets]
        · obtain ⟨rfl, _⟩ := tf e; simp [sets]
        · obtain ⟨rfl, rfl⟩ := tf e
          rw [show Verification.pop ρ' ρ' = ρ' by simp [Verification.pop]]
          exact hH.within (hX n) ih hm fun p hp => by cases List.mem_singleton.1 hp; exact hq
      · exact past_ok ht hs hsel0 hj hf (fun h => lst hm (hb h).1) fun _ _ => ih _ _ _ _ _ hm
    · exact hH.switch (hX n) ih (fun _ _ _ h => sts_nil hH.before h) h hs hd
end Leanto.Backend.Flow
