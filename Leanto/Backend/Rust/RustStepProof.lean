import Leanto.Backend.Rust.RustScope
import Leanto.Backend.Branch
/-!
# Each kind of statement does what the proved tree's does

`GoOk`: what is asked of the function that writes the statements in a statement, and those after it. Here it is taken for
granted, and each function of RustTree.lean that uses it is right.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Read (RE St B Pat blockLike)
open Model
attribute [local instance] rustLang

/-! ## What bodies mention -/

section
variable {x : String}
theorem usesS_app : ∀ {a b : List St}, usesS x (a ++ b) = (usesS x a || usesS x b)
  | [], _ => by simp [usesS]
  | s :: a, b => by simp only [List.cons_append, usesS, usesS_app (a := a), Bool.or_assoc]
theorem uses_block {ss e} : usesB x (block ss e) = (usesS x ss || usesO x e) := by
  cases e with
  | some e => rfl
  | none =>
    unfold block; split
    · rename_i h; split
      · obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 h
        simp [usesB, usesS_app, usesS, usesO, uses1]
      · rfl
    · rfl
theorem uses_nil : usesB x (.mk [] none) = false := rfl
theorem uses_then {a b} : usesB x (andThen a b) = (usesB x a || usesB x b) := by
  unfold andThen; split
  · rename_i h; rw [empty_eq h, uses_nil, Bool.or_false]
  · cases a with | mk ss e => cases b with | mk ss' e' =>
    dsimp only; rw [uses_block]
    cases e <;> simp [usesB, usesS_app, usesS, usesO, uses1, Bool.or_assoc]
theorem uses_after {s b} : usesB x (after s b) = (uses1 x s || usesB x b) := by
  rw [after, uses_then, uses_block]; simp [usesS, usesO]
theorem uses_gives {e} : usesB x (gives e) = uses x e := by simp [gives, usesB, usesS, usesO]
theorem uses_else {b} : usesE x (orElse b) = usesB x b := by
  unfold orElse; split
  · rename_i h; rw [empty_eq h]; rfl
  · rfl
theorem free_after {D : List String} {s b} : Free D (usesB · (after s b)) ↔ Free D (uses1 · s) ∧ Free D (usesB · b) := by
  rw [← Free.or]; simp only [uses_after]
theorem free_then {D : List String} {a b} : Free D (usesB · (andThen a b)) ↔ Free D (usesB · a) ∧ Free D (usesB · b) := by
  rw [← Free.or]; simp only [uses_then]
theorem uses_value {b} : uses x (asValue b) = usesB x b := by
  unfold asValue; split
  · simp [usesB, usesS, usesO]
  · simp [uses]
end

variable [JHost] {W : W} {K : Calls} {M : Module} {S S' : List String} {c c' c0 : Cx} {ρ ρ' ρ0 ρ1 : JEnv} {σ σ' σ0 σ1 γ γ' : Model.Env}
  {t : Ty} {w : J} {v : Val} {x y : String} {Q : Ctl → Prop} {b : B} {ss : List JS} {o : Out}

/-! ## Where statements stand -/

/-- `c` tells of `ρ` and of `γ ++ σ`, and what has changed since `c0`. -/
structure At (W : Tree.W) (S : List String) (c0 : Cx) (ρ0 : JEnv) (σ0 : Model.Env) (c : Cx) (ρ : JEnv) (σ γ : Model.Env) : Prop where
  ghost : Ghost W c ρ σ γ
  since : Since W S c0 ρ0 σ0 ρ σ
  under : Under c0 c
  used : ∀ x y t, c0.vars.lookup x = some (y, t) → y ∈ c0.taken
omit [JHost] in
theorem At.start (h : Ghost W c ρ σ γ) : At W S c ρ σ c ρ σ γ := ⟨h, .refl h, .refl, h.state.used⟩
omit [JHost] in
theorem At.state (h : At W S c0 ρ0 σ0 c ρ σ γ) : State W c ρ (γ ++ σ) := h.ghost.state

/-! ## Knowing more -/

omit [JHost] in
theorem Under.of (h : c'.vars = c.vars ∧ c'.taken = c.taken ∧ c'.unset = c.unset) : Under c c' := by
  obtain ⟨a, b, d⟩ := h
  exact ⟨fun _ _ h => by rw [a]; exact h, fun _ h => by rw [b]; exact h, fun _ _ h => by rw [← d]; exact h, fun _ _ _ h h' => by rw [a, h'] at h; cases h⟩
theorem At.learn (h : At W S c0 ρ0 σ0 c ρ σ γ) {q b} (hq : DEv K ρ q (.bool b)) : At W S c0 ρ0 σ0 (c.learn b q) ρ σ γ := by
  have hr := learn_rest (e := q) (c := c) (b := b)
  exact ⟨⟨learn_ok h.state hq, by rw [hr.1, hr.2.1]; exact h.ghost.clear⟩, h.since, h.under.trans (.of hr), h.used⟩
/-- What each of the tests `qs` gave. -/
def Gave (K : Calls) (ρ : JEnv) (qs : List (Bool × JE)) : Prop := ∀ p ∈ qs, DEv K ρ p.2 (.bool p.1)
def learnAll (c : Cx) (qs : List (Bool × JE)) : Cx := qs.foldl (fun c (v, q) => c.learn v q) c
theorem At.learns : ∀ {qs : List (Bool × JE)} {c}, At W S c0 ρ0 σ0 c ρ σ γ → Gave K ρ qs → At W S c0 ρ0 σ0 (learnAll c qs) ρ σ γ ∧
    (learnAll c qs).vars = c.vars ∧ (learnAll c qs).taken = c.taken ∧ (learnAll c qs).unset = c.unset
  | [], _, h, _ => ⟨h, rfl, rfl, rfl⟩
  | (b, q) :: qs, c, h, hq => by
    obtain ⟨a, a1, a2, a3⟩ := At.learns (h.learn (hq _ (.head _))) fun p hp => hq p (.tail _ hp)
    have hr := learn_rest (e := q) (c := c) (b := b)
    exact ⟨a, a1.trans hr.1, a2.trans hr.2.1, a3.trans hr.2.2⟩
/-- A value of which a test says something: it is there, and its type's constructors can be told apart. -/
def Told (W : Tree.W) (K : Calls) (c : Cx) (ρ : JEnv) (e : JE) : Prop :=
  ∃ w, DEv K ρ e w ∧ ∀ t v d, (∀ t', ty c e = some t' → t' = t) → W.data t = some d → Same W t w v → tagged d
theorem told_ok : ∀ {q : JE} {b}, State W c ρ σ → DEv K ρ q (.bool b) → ∀ e ∈ told c b q, Told W K c ρ e
  | .and x y, b, hs, h, e, he => by
    cases b
    · simp [told] at he
    · cases h with | andT h1 h2 =>
      simp only [told, ite_true, List.mem_append] at he
      exact he.elim (told_ok hs h1 e) (told_ok hs h2 e)
  | .or x y, b, hs, h, e, he => by
    cases b
    · cases h with | orF h1 h2 =>
      simp only [told, Bool.false_eq_true, ite_false, List.mem_append] at he
      exact he.elim (told_ok hs h1 e) (told_ok hs h2 e)
    · simp [told] at he
  | .not q, b, hs, h, e, he => by
    generalize hj : J.bool b = j at h
    cases h with | not h => cases hj; simp only [told, Bool.not_not] at he; exact told_ok hs h e he
  | .var _, _, hs, h, e, he | .big .., _, hs, h, e, he | .num .., _, hs, h, e, he | .str _, _, hs, h, e, he | .bool _, _, hs, h, e, he
  | .null, _, hs, h, e, he | .obj .., _, hs, h, e, he | .arr _, _, hs, h, e, he | .spread .., _, hs, h, e, he | .mem .., _, hs, h, e, he
  | .idx .., _, hs, h, e, he | .cond .., _, hs, h, e, he | .call .., _, hs, h, e, he | .prim .., _, hs, h, e, he | .host .., _, hs, h, e, he
  | .isNull _, _, hs, h, e, he | .ncmp .., _, hs, h, e, he | .eqs .., _, hs, h, e, he => by
    have hm := says_means (norm_means (c := c) h)
    simp only [told, List.mem_map, List.mem_append] at he
    obtain ⟨p, hp, rfl⟩ := he
    have : ∃ b, Tests K c ρ p.1 p.2 b := hp.elim (fun h => ⟨_, hm.1 p h⟩) fun h => ⟨_, hm.2 p h⟩
    obtain ⟨b, ht⟩ := this
    obtain ⟨w, h1, h2⟩ := tests_ok hs ht
    exact ⟨w, h1, fun t v d ht' hd hv => (h2 t v d hd hv ht').1⟩

/-! ## Names for the fields -/

/-- What `naming` writes, where the constructor is the one that it is for: more names, that the body mentions. -/
theorem naming_ok (hA : At W S c0 ρ0 σ0 c ρ σ γ) {e s body p names'} (h : naming c e s body = some (b, p, names')) (he : DEv K ρ e w) (ht : ty c e = some t)
    {d : Data} (hd : W.data t = some d) (hw : Same W t w v) (tg : tagged d) :
    (¬ Is d s w → Pat.run v p = some none) ∧ (Is d s w → ∃ new γ' c', Pat.run v p = some (some new) ∧ (names' = false → new = []) ∧ body c' = some b ∧
      At W S c0 ρ0 σ0 c' ρ (new ++ σ) γ' ∧ (Free (Model.names γ) (usesB · b) → Free (Model.names γ') (usesB · b)) ∧ Under c c' ∧ c'.vars = c.vars ∧ c'.unset = c.unset) := by
  simp only [naming, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨ns, d', c1⟩, hn, b', hb, rfl, rfl, rfl⟩ := h
  dsimp only at hb ⊢
  have hs := hA.state
  obtain ⟨t', q, cs, tk, ht', hd', hp, hl, rfl, n1, n2, n3, n4⟩ := name_eq hs hn
  rw [ht] at ht'; cases ht'
  rw [hd] at hd'; cases hd'
  have sub : ((ns.filter fun f => usesB f.2 b').map (·.1)).Sublist (cs.map (·.1)) := n1 ▸ List.filter_sublist.map _
  have pat := pattern_ok hs hw hd tg hl sub
  refine ⟨pat.2, fun hi => ⟨_, binds W v (ns.filter fun f => !usesB f.2 b') ++ γ, _, pat.1 hi, ?_, hb, ⟨⟨?_, ?_⟩, ?_, ?_, hA.used⟩, ?_, ?_, rfl, rfl⟩⟩
  · intro h; simp only [Bool.not_eq_false', List.isEmpty_iff] at h; rw [h]; rfl
  · refine (name_state hs hn he ht hw tg hi).congr fun y => ?_
    -- the same names in another order
    have hu : ∀ {u : Bool} {y}, y ∈ (ns.filter fun f => usesB f.2 b' == u).map (·.2) → y ∈ ns.map (·.2) ∧ usesB y b' = u := by
      intro u y h; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      have := List.mem_filter.1 hp; exact ⟨List.mem_map_of_mem this.1, by simpa using this.2⟩
    have e1 : (ns.filter fun f => usesB f.2 b') = ns.filter fun f => usesB f.2 b' == true := by simp
    have e2 : (ns.filter fun f => !usesB f.2 b') = ns.filter fun f => usesB f.2 b' == false := by simp
    have get : ∀ u, y ∈ ns.map (·.2) → usesB y b' = u → (binds W v (ns.filter fun f => usesB f.2 b' == u)).lookup y = (binds W v ns).lookup y := by
      intro u hy hu
      obtain ⟨⟨f, y'⟩, hp, rfl⟩ := List.mem_map.1 hy
      rw [binds_get n2 hp, binds_get ((List.filter_sublist.map _).nodup n2) (List.mem_filter.2 ⟨hp, by simp [hu]⟩)]
    rw [e1, e2]
    simp only [lookup_append]
    by_cases hy : y ∈ ns.map (·.2)
    · have hy' : y ∉ γ.map (·.1) := fun h => (n3 y hy).1 (hA.ghost.clear y h).1
      cases hbu : usesB y b' with
      | true =>
        rw [get true hy hbu, binds_none (fun h => by have := (hu h).2; rw [hbu] at this; cases this), look_none hy']; simp
      | false => 
        rw [get false hy hbu]
        obtain ⟨⟨f, y'⟩, hp, rfl⟩ := List.mem_map.1 hy
        rw [binds_get n2 hp]; rfl
    · rw [binds_none fun h => hy (hu h).1, binds_none fun h => hy (hu h).1, binds_none hy]; simp
  · intro y hy
    simp only [Model.names, List.map_append, List.mem_append] at hy
    rcases hy with hy | hy
    · rw [binds_names] at hy
      have hy := (List.filter_sublist.map _).subset hy
      exact ⟨(n3 y hy).2, fun x t h => (n3 y hy).1 (hs.used _ _ _ h)⟩
    · exact ⟨n4 _ (hA.ghost.clear y hy).1, (hA.ghost.clear y hy).2⟩
  · refine hA.since.grow (fun y hy h => ?_) hA.used
    rw [Model.names, binds_names] at hy
    exact (n3 y ((List.filter_sublist.map _).subset hy)).1 (hA.under.taken _ h)
  · exact hA.under.trans ⟨fun _ _ h => h, n4, fun _ _ h => h, fun _ _ _ h h' => by rw [show c.vars.lookup _ = _ from h] at h'; cases h'⟩
  · intro hf y hy
    simp only [Model.names, List.map_append, List.contains_iff_mem, List.mem_append] at hy
    rcases hy with hy | hy
    · rw [binds_names] at hy; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      simpa using (List.mem_filter.1 hp).2
    · exact hf y (List.contains_iff_mem.2 hy)
  · exact ⟨fun _ _ h => h, n4, fun _ _ h => h, fun _ _ _ h h' => by rw [show c.vars.lookup _ = _ from h] at h'; cases h'⟩

omit [JHost] in
theorem naming_normal {e s body p n} (hb : ∀ c b, body c = some b → Normal b) (h : naming c e s body = some (b, p, n)) : Normal b := by
  simp only [naming, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, _, _, h, rfl, _, _⟩ := h; exact hb _ _ h

/-! ## Expressions, where names are missing -/

theorem ghost_ev (h : Ghost W c ρ σ γ) {r : Rec} (hr : Good W K M r) {e x} (hx : r c t e = some x) (hf : Free (names γ) (uses · x)) (hw : DEv K ρ e w) :
    ∃ v, Evals M σ x v ∧ Same W t w v := by
  obtain ⟨v, a, b⟩ := hr _ _ _ _ _ _ h.state hx _ hw
  exact ⟨v, evals_there hf ghost_rel a, b⟩

/-! ## What tests settle -/

omit [JHost] in
theorem settle_normal {on : Cx → JE → Option RE} {body : Cx → Option B} (hb : ∀ c b, body c = some b → Normal b) : ∀ {es c' seen b}, settle on c c' seen es body = some b → Normal b
  | [], _, _, _, h => hb _ _ (by simpa only [settle] using h)
  | e :: es, c', seen, b, h => by
    unfold settle at h
    split at h
    · split at h
      · exact settle_normal hb h
      · split at h
        · exact settle_normal hb h
        · split at h
          · exact settle_normal hb h
          · split at h; · cases h
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨⟨b1, p, n⟩, hn, h⟩ := h
            have := naming_normal (fun _ _ h => settle_normal hb h) hn
            dsimp only at h
            simp only [Option.some.injEq] at h
            obtain ⟨_, _, rfl⟩ := h
            split; exact normal_after this; exact this
    · exact settle_normal hb h
theorem settle_ok {r : Rec} (hr : Good W K M r) {body : Cx → Option B} (hn : ∀ c b, body c = some b → Normal b) {c2 : Cx} (hc : ∀ t, c.data t = W.data t)
    (hb : ∀ c1 b1 σ1 γ1, body c1 = some b1 → At W S c0 ρ0 σ0 c1 ρ σ1 γ1 → Free (names γ1) (usesB · b1) → Under c2 c1 → c1.vars = c2.vars → c1.unset = c2.unset → Runs M σ1 b1 Q) :
    ∀ {es c' σ γ seen b}, At W S c0 ρ0 σ0 c' ρ σ γ → Under c2 c' → c'.vars = c2.vars → c'.unset = c2.unset → (∀ e ∈ es, Told W K c ρ e) →
      settle (on r) c c' seen es body = some b → Free (names γ) (usesB · b) → Runs M σ b Q
  | [], c', σ, γ, seen, b, hA, hu, h1, h2, _, h, hf => hb _ _ _ _ (by simpa only [settle] using h) hA hf hu h1 h2
  | e :: es, c', σ, γ, seen, b, hA, hu, h1, h2, ht, h, hf => by
    have ht' : ∀ e ∈ es, Told W K c ρ e := fun e he => ht e (.tail _ he)
    unfold settle at h
    split at h
    · rename_i p t d hp hty hd
      split at h
      · exact settle_ok hr hn hc hb hA hu h1 h2 ht' h hf
      · split at h
        · exact settle_ok hr hn hc hb hA hu h1 h2 ht' h hf
        · split at h
          · exact settle_ok hr hn hc hb hA hu h1 h2 ht' h hf
          · rename_i s _ hk
            split at h; · cases h
            rename_i hsame
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨⟨b1, pt, n⟩, hnm, h⟩ := h
            have hd' : W.data t = some d := by rw [← hc t, ← hd, hty]; rfl
            obtain ⟨w, hw, tg⟩ := ht e (.head _)
            have hsame : ∀ t', ty c e = some t' → t' = t := fun t' h' => by rw [h'] at hsame; simpa using hsame
            dsimp only at h
            have next : ∀ {v}, Same W t w v → ∃ new γ', Pat.run v pt = some (some new) ∧ (n = false → new = []) ∧
                (Free (names γ) (usesB · b1) → Runs M (new ++ σ) b1 Q) := fun {v} sv => by
              have tg := tg t v d hsame hd' sv
              obtain ⟨new, γ', c1, p1, p2, p3, p4, p5, p6, p7, p8⟩ := (naming_ok hA hnm hw hty hd' sv tg).2 (known_ok hA.state hd' tg sv hw hk)
              exact ⟨new, γ', p1, p2, fun hf => settle_ok hr hn hc hb p4 (hu.trans p6) (p7.trans h1) (p8.trans h2) ht' p3 (p5 hf)⟩
            have hn1 := naming_normal (fun _ _ h => settle_normal hn h) hnm
            simp only [Option.bind_eq_some_iff, Option.some.injEq, on, Option.bind_eq_bind] at h
            obtain ⟨x, ⟨t', hty', hx⟩, rfl⟩ := h
            rw [hty] at hty'; cases hty'
            obtain ⟨v, hv, sv⟩ := hr _ _ _ _ _ _ hA.state hx _ hw
            obtain ⟨new, γ', p1, p2, p3⟩ := next sv
            split at hf
            · rename_i hnt
              obtain ⟨f1, f2⟩ := free_after.1 hf
              simp only [uses1] at f1
              have fx : Free (names γ) (uses · x) ∧ Free (names γ) (usesB · b1) := ⟨(Free.or.1 f1).1, f2⟩
              rw [ite_eq_left hnt]
              exact after_else hn1 (evals_there fx.1 ghost_rel hv) p1 (p3 fx.2)
            · rename_i hnt
              rw [ite_eq_right hnt]
              have := p3 hf; rw [p2 (by simpa using hnt)] at this; exact this
    · exact settle_ok hr hn hc hb hA hu h1 h2 ht' h hf

end Leanto.Backend.Rust.Tree
