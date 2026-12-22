import Leanto.Backend.Rust.RustScope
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

variable [JHost] {W : W} {K : Calls} {M : Module} {f : F} {S S' : List String} {c c' c0 : Cx} {ρ ρ' ρ0 ρ1 : JEnv} {σ σ' σ0 σ1 γ γ' : Model.Env}
  {t : Ty} {w : J} {v : Val} {x y : String} {Q : Ctl → Prop} {k : Rest} {last la : Tail} {later : String → Bool} {b : B} {ss : List JS} {o : Out}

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

/-- What the end of `ss` is known to be, where the rest begins with `c1`. -/
structure Ended (c : Cx) (last : Tail) (ss : List JS) (c1 : Cx) : Prop where
  under : Under c c1
  gave : ∀ z, giving z ss = true → (c.vars.lookup z).isSome → c1.unset.contains z = false
  still : ∀ x t, last = .gives x t → giving x ss = false
/-- What is asked where `ss` end, for `Q` to be so of all. -/
def Ends (W : Tree.W) (M : Module) (f : F) (S : List String) (c0 : Cx) (ρ0 : JEnv) (σ0 : Model.Env) (c : Cx) (last : Tail) (ss : List JS) (k : Rest) (Q : Ctl → Prop) : Out → Prop
  | .ret w => ∀ v, Same W f.ret w v → Q (.ret v) ∧ (last = .result → ∀ σ1, Q (.val v σ1))
  | .cont ρ1 => ∀ σ1, Since W S c0 ρ0 σ0 ρ1 σ1 → Q (.cont σ1) ∧ (last = .round → Q (.val .unit σ1))
  | .next ρ1 =>
    (∀ c1 b1 σ1 γ1, k c1 = some b1 → At W S c0 ρ0 σ0 c1 ρ1 σ1 γ1 → Free (names γ1) (usesB · b1) → Ended c last ss c1 → Runs M σ1 b1 Q) ∧
    ∀ x t v w σ1, last = .gives x t → (∀ u, ρ1.lookup x = some u → u = w) → Same W t w v → Since W S c0 ρ0 σ0 ρ1 σ1 → ss ≠ [] →
      Q (.val v σ1)

structure GoOk (W : Tree.W) (K : Calls) (M : Module) (f : F) (go : Go) : Prop where
  nil : ∀ {c last later k b}, go c last later [] k = some b → k c = some b
  normal : ∀ {c last later ss k b}, (∀ c b, k c = some b → Normal b) → go c last later ss k = some b → Normal b
  does : ∀ {S c0 ρ0 σ0 c ρ σ γ last later ss k b o Q}, At W S c0 ρ0 σ0 c ρ σ γ → (last ≠ .more → k = done) → (∀ x ∈ sets ss, x ∈ S) →
    (∀ c b, k c = some b → Normal b) → go c last later ss k = some b → Free (names γ) (usesB · b) → DSs K ρ ss o →
    Ends W M f S c0 ρ0 σ0 c last ss k Q o → Runs M σ b Q
theorem done_normal : ∀ c b, done c = some b → Normal b := fun _ _ h => by cases h; exact normal_empty

/-! ## Knowing more -/

omit [JHost] in
theorem learn_rest : ∀ {e : JE} {c : Cx} {b}, (c.learn b e).vars = c.vars ∧ (c.learn b e).taken = c.taken ∧ (c.learn b e).unset = c.unset
  | .and x y, c, b => by
    simp only [Cx.learn]; split
    · obtain ⟨a1, a2, a3⟩ := learn_rest (e := y) (c := c.learn true x) (b := true); obtain ⟨b1, b2, b3⟩ := learn_rest (e := x) (c := c) (b := true)
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
    · exact ⟨rfl, rfl, rfl⟩
  | .or x y, c, b => by
    simp only [Cx.learn]; split
    · exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨a1, a2, a3⟩ := learn_rest (e := y) (c := c.learn false x) (b := false); obtain ⟨b1, b2, b3⟩ := learn_rest (e := x) (c := c) (b := false)
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
  | .not e, c, b => by simp only [Cx.learn]; exact learn_rest (e := e)
  | .var _, _, _ | .big .., _, _ | .num .., _, _ | .str _, _, _ | .bool _, _, _ | .null, _, _ | .obj .., _, _
  | .arr _, _, _ | .spread .., _, _ | .mem .., _, _ | .idx .., _, _ | .cond .., _, _ | .call .., _, _
  | .prim .., _, _ | .host .., _, _ | .isNull _, _, _ | .ncmp .., _, _ | .eqs .., _, _ => ⟨rfl, rfl, rfl⟩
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

theorem naming_normal {e s body p n} (hb : ∀ c b, body c = some b → Normal b) (h : naming c e s body = some (b, p, n)) : Normal b := by
  simp only [naming, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, _, _, h, rfl, _, _⟩ := h; exact hb _ _ h

/-! ## Expressions, where names are missing -/

theorem ghost_ev (h : Ghost W c ρ σ γ) {r : Rec} (hr : Good W K M r) {e x} (hx : r c t e = some x) (hf : Free (names γ) (uses · x)) (hw : DEv K ρ e w) :
    ∃ v, Evals M σ x v ∧ Same W t w v := by
  obtain ⟨v, a, b⟩ := hr _ _ _ _ _ _ h.state hx _ hw
  exact ⟨v, evals_there hf ghost_rel a, b⟩

/-! ## What tests settle -/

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
            simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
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

/-! ## One statement, and those after it -/

/-- What the statements after `s` have to do, where `o'` came of `s` itself. -/
def Seq (K : Calls) (ρ : JEnv) (rest : List JS) (g : JEnv → JEnv) (o : Out) : Out → Prop
  | .ret w => o = .ret w
  | .cont ρ' => o = .cont (g ρ')
  | .next ρ' => DSs K (g ρ') rest o
def compound : JS → Bool | .block _ | .ifS .. | .switch .. => true | _ => false
theorem sel_ok {s : JS} (hs : compound s = true) (h : DSs K ρ (s :: ss) o) : ∃ b o', DSel K ρ s b ∧ DSs K ρ b o' ∧ Seq K ρ ss (Verification.pop ρ) o o' := by
  cases h <;> simp [compound] at hs
  · exact ⟨_, .ret _, ‹_›, ‹_›, rfl⟩
  · exact ⟨_, .cont _, ‹_›, ‹_›, rfl⟩
  · exact ⟨_, _, ‹_›, ‹_›, ‹_›⟩
/-- What is asked of statements is asked of others that give the same variables their values. -/
theorem Ends.swap (E : Ends W M f S c0 ρ0 σ0 c last ss k Q o) (hu : Under c c') {ss' : List JS} (hg : ∀ z, giving z ss = true → giving z ss' = true) (hn : ss ≠ []) :
    Ends W M f S c0 ρ0 σ0 c' last ss' k Q o := by
  cases o with
  | ret | cont => exact E
  | next ρ1 =>
    refine ⟨fun c1 b1 σ1 γ1 h1 hA hf he => E.1 c1 b1 σ1 γ1 h1 hA hf ⟨hu.trans he.under, fun z hz h => he.gave z (hg z hz) ?_, fun x t hl => ?_⟩,
      fun x t v w σ1 h1 h2 h3 h4 _ => E.2 x t v w σ1 h1 h2 h3 h4 hn⟩
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h; rw [hu.vars _ _ hp]; rfl
    · have := he.still x t hl
      rw [Bool.eq_false_iff] at this ⊢; exact fun h => this (hg x h)
/-- What is asked of `s :: rest` is asked of `rest`. -/
theorem Ends.rest {s : JS} (E : Ends W M f S c0 ρ0 σ0 c last (s :: ss) k Q o) (hu : Under c c')
    (hg : ss = [] → ∀ z, giving1 z s = true → (c.vars.lookup z).isSome → c'.unset.contains z = false)
    (hn : ss = [] → ∀ x t, last = .gives x t → giving1 x s = false) : Ends W M f S c0 ρ0 σ0 c' last ss k Q o := by
  cases o with
  | ret | cont => exact E
  | next ρ1 =>
    refine ⟨fun c1 b1 σ1 γ1 h1 hA hf he => E.1 c1 b1 σ1 γ1 h1 hA hf ⟨hu.trans he.under, fun z hz hv => ?_, fun x t ht => ?_⟩, fun x t v w σ1 h1 h2 h3 h4 _ => E.2 x t v w σ1 h1 h2 h3 h4 (by simp)⟩
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hv
      have hv' : (c'.vars.lookup z).isSome := by rw [hu.vars _ _ hp]; rfl
      cases ss with
      | nil =>
        cases e : c1.unset.contains z with
        | false => rfl
        | true => have := he.under.unset z hv' e; rw [hg rfl z hz hv] at this; cases this
      | cons s' ss =>
        rw [giving] at hz; · exact he.gave z (Bool.and_eq_true _ _ ▸ hz).2 hv'
        · nofun
    · cases ss with
      | nil => exact hn rfl x t ht
      | cons s' ss => rw [giving, he.still x t ht, Bool.and_false]; nofun
/-- What is asked where more is known. -/
theorem Ends.more (E : Ends W M f S c0 ρ0 σ0 c last ss k Q o) (hu : Under c c') (hv : c'.vars = c.vars) : Ends W M f S c0 ρ0 σ0 c' last ss k Q o := by
  cases o with
  | ret | cont => exact E
  | next ρ1 => exact ⟨fun c1 b1 σ1 γ1 h1 hA hf he => E.1 c1 b1 σ1 γ1 h1 hA hf ⟨hu.trans he.under, fun z hz h => he.gave z hz (by rw [hv]; exact h), he.still⟩, E.2⟩
theorem no_more {rest : List JS} {go : Go} {bm} (hG : GoOk W K M f go) (hk : last ≠ .more → k = done) (hm : go c last later rest k = some bm)
    (h : (last.no !rest.isEmpty) ≠ .more) : rest = [] ∧ (last.no !rest.isEmpty) = last ∧ bm = .mk [] none := by
  cases rest with
  | cons => exact absurd rfl h
  | nil =>
    have hl : last ≠ .more := h
    refine ⟨rfl, rfl, ?_⟩
    have := hG.nil hm; rw [hk hl] at this; cases this; rfl

/-- What is asked of a scope of its own, for the whole and the statements after it to do what they should. `Qi`: what is asked of
the scope. -/
theorem scope_ends {s : JS} {rest : List JS} {go : Go} {bm bd ci o' Qi} (hG : GoOk W K M f go) (hA : At W S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more → k = done)
    (hS : ∀ x ∈ sets (s :: rest), x ∈ S) (hkn : ∀ c b, k c = some b → Normal b) (hm : go (c.past s) last later rest k = some bm) (hf : Free (names γ) (usesB · bm))
    (hgive : ∀ z, giving1 z s = true → giving z bd = true) (hci : Under c ci) (hcv : ci.vars = c.vars)
    (hs : Seq K ρ rest (Verification.pop ρ) o o') (E : Ends W M f S c0 ρ0 σ0 c last (s :: rest) k Q o) 
    (q1 : ∀ v, Q (.ret v) → Qi (.ret v))
    (q2 : ∀ σ1, ∃ σ2, (σ2 = σ1 ∨ σ2 = Model.pop σ σ1) ∧ (Q (.cont σ2) → Qi (.cont σ1)) ∧ ∀ v, Go' M bm Q (.val v σ2) → Qi (.val v σ1)) :
    Ends W M f (sets1 s) c ρ σ ci (last.no !rest.isEmpty) bd done Qi o' := by
  have hS' : ∀ x ∈ sets1 s, x ∈ S := fun x hx => hS x (by rw [sets]; exact List.mem_append_left _ hx)
  have hS2 : ∀ x ∈ sets rest, x ∈ S := fun x hx => hS x (by rw [sets]; exact List.mem_append_right _ hx)
  have stop : ∀ {la}, (last.no !rest.isEmpty) = la → la ≠ .more → rest = [] ∧ last = la ∧ bm = .mk [] none := by
    rintro _ rfl h; obtain ⟨a, b, d⟩ := no_more hG hk hm h; exact ⟨a, b.symm, d⟩
  cases o' with
  | ret w =>
    cases hs
    refine fun v hv => ⟨q1 v (E v hv).1, fun hl σ1 => ?_⟩
    obtain ⟨_, h1, rfl⟩ := stop hl nofun
    obtain ⟨σ2, _, _, h2⟩ := q2 σ1
    exact h2 v ((E v hv).2 h1 σ2)
  | cont ρ' =>
    cases hs
    intro σ1 h1
    obtain ⟨σ2, h2, h3, h4⟩ := q2 σ1
    have := E σ2 (hA.since.scope hA.under hA.used hS' h1 h2)
    refine ⟨h3 this.1, fun hl => h4 _ ?_⟩
    obtain ⟨_, h1, rfl⟩ := stop hl nofun
    exact this.2 h1
  | next ρ' =>
    refine ⟨fun c1 b1 σ1 γ1 h1 hB _ he => ?_, fun x t v w σ1 hl hx hv h1 _ => ?_⟩
    · cases h1
      obtain ⟨σ2, h2, _, h4⟩ := q2 σ1
      refine .empty (h4 _ (go_unit ?_))
      have hgave : ∀ x y t w, c.vars.lookup x = some (y, t) → giving1 x s = true → ρ'.lookup x = some w → ∃ v, σ1.lookup y = some v ∧ Same W t w v := by
        intro x y t w a b d
        have a' := hB.under.vars _ _ a
        obtain ⟨v, e1, e2⟩ := hB.state.vars x y t w a' (he.gave x (hgive x b) (by rw [hcv, a]; rfl)) d
        exact ⟨v, by rw [hB.ghost.look a'] at e1; exact e1, e2⟩
      have hP : At W S c0 ρ0 σ0 (c.past s) (Verification.pop ρ ρ') σ2 γ :=
        ⟨ghost_past hA.ghost hB.since (fun _ h => h) hgave h2, hA.since.scope hA.under hA.used hS' hB.since h2, hA.under.trans past_under, hA.used⟩
      refine hG.does hP hk hS2 hkn hm hf hs (E.rest past_under ?_ ?_)
      · intro _ z hz hv
        rw [Bool.eq_false_iff]; intro h
        have := (List.mem_filter.1 (List.contains_iff_mem.1 h)).2
        simp [hz, hv] at this
      · rintro rfl x t rfl
        cases e : giving1 x s with
        | false => rfl
        | true => have := he.still x t rfl; rw [hgive x e] at this; cases this
    · obtain ⟨σ2, h2, _, h4⟩ := q2 σ1
      obtain ⟨rfl, h5, rfl⟩ := stop hl nofun
      cases hs
      refine h4 _ (E.2 x t v w σ2 h5 (fun u hu => hx u ?_) hv (hA.since.scope hA.under hA.used hS' h1 h2) nofun)
      obtain ⟨p1, _, p3⟩ := jpop h1.ext h1.once
      rw [← p3 x (by rw [← p1]; exact in_vnames.2 (by rw [hu]; rfl))]; exact hu

/-! ## Declarations and assignments -/

omit [JHost] in
theorem At.declare (hA : At W S c0 ρ0 σ0 c ρ σ γ) (hx : c.vars.lookup x = none) (hS : x ∈ ρ0.map (·.1) → x ∈ S) (hl : ∀ z, z ≠ x → ρ'.lookup z = ρ.lookup z)
    (hn : (ρ'.map (·.1)).Nodup) (he : ∃ E, ρ'.map (·.1) = E ++ ρ.map (·.1)) {U : List String} (hU : ∀ z, z ≠ x → (U.contains z = true ↔ c.unset.contains z = true))
    (hv : U.contains x = false → ∀ w, ρ'.lookup x = some w → Same W t w v) :
    At W S c0 ρ0 σ0 { (c.declare x t).1 with unset := U } ρ' (((c.declare x t).2, v) :: σ) γ := by
  have hs := hA.state
  have fr : (c.declare x t).2 ∉ c.taken := hs.free _ _
  have h0 : c0.vars.lookup x = none := by
    cases e : c0.vars.lookup x with
    | none => rfl
    | some p => rw [hA.under.vars _ _ e] at hx; cases hx
  refine ⟨⟨(state_declare hs hx hl hn (fun z hz h => (hU z hz).2 h) hv (fun z hz h => (hU z hz).1 h)).congr fun z => ?_, fun y hy => ?_⟩, ?_, ?_, hA.used⟩
  · by_cases hz : z = (c.declare x t).2
    · subst hz; rw [look_cons_eq, look_app fun h => fr (hA.ghost.clear _ h).1, look_cons_eq]
    · rw [look_cons_ne hz, lookup_append, lookup_append, look_cons_ne hz]
  · have := hA.ghost.clear y hy
    refine ⟨.tail _ this.1, fun z t' h => ?_⟩
    by_cases hz : z = x
    · subst hz; have h : List.lookup z ((z, (c.declare z t).2, t) :: c.vars) = _ := h
      rw [look_cons_eq] at h; cases h; exact fr this.1
    · have h : List.lookup z ((x, (c.declare x t).2, t) :: c.vars) = _ := h
      rw [look_cons_ne hz] at h; exact this.2 z t' h
  · refine .own (.grow (new := [_]) hA.since ?_ hA.used) hS hn he hl h0
    intro y hy h; simp only [Model.names, List.map_cons, List.map_nil, List.mem_singleton] at hy; subst hy
    exact fr (hA.under.taken _ h)
  · refine hA.under.trans ⟨fun z p h => ?_, fun _ h => .tail _ h, fun z hz h => ?_, fun z y t' h h' => ?_⟩
    · have : z ≠ x := fun e => by subst e; rw [hx] at h; cases h
      exact (look_cons_ne this).trans h
    · exact (hU z fun e => by subst e; rw [hx] at hz; cases hz).1 h
    · by_cases hz : z = x
      · subst hz; have h : List.lookup z ((z, (c.declare z t).2, t) :: c.vars) = _ := h
        rw [look_cons_eq] at h; cases h; exact fr
      · have h : List.lookup z ((x, (c.declare x t).2, t) :: c.vars) = _ := h
        rw [look_cons_ne hz, h'] at h; cases h

variable {r : Rec} {go : Go} {rest : List JS}
theorem stConst_normal (hG : GoOk W K M f go) (hk : ∀ c b, k c = some b → Normal b) {e} (h : stConst r go c last later x t e rest k = some b) : Normal b := by
  simp only [stConst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, _, h, rfl⟩ := h; exact normal_after (hG.normal hk h)
/-- (The value is told where more of the proved tree's variables are there, `ρ1`, than the statements after it have.) -/
theorem stConst_ok (hr : Good W K M r) (hG : GoOk W K M f go) (hA : At W S c0 ρ0 σ0 c ρ σ γ) (hA1 : At W S c0 ρ0 σ0 c ρ1 σ γ) (hk : last ≠ .more → k = done) (hS : ∀ x ∈ sets rest, x ∈ S)
    (hkn : ∀ c b, k c = some b → Normal b) {e} (h : stConst r go c last later x t e rest k = some b) (hf : Free (names γ) (usesB · b))
    (hx : c.vars.lookup x = none) (hS' : x ∈ ρ0.map (·.1) → x ∈ S) (hl : ∀ z, z ≠ x → ρ'.lookup z = ρ.lookup z) (hl' : ∀ u, ρ'.lookup x = some u → u = w)
    (hn : (ρ'.map (·.1)).Nodup) (he : ∃ E, ρ'.map (·.1) = E ++ ρ.map (·.1)) (hw : DEv K ρ1 e w) (hd : DSs K ρ' rest o)
    (E : Ends W M f S c0 ρ0 σ0 (c.declare x t).1 last rest k Q o) : Runs M σ b Q := by
  simp only [stConst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨s, hs, bm, hm, rfl⟩ := h
  obtain ⟨f1, f2⟩ := free_after.1 hf
  simp only [uses1, usesO] at f1
  obtain ⟨v, hv, sv⟩ := ghost_ev hA1.ghost hr hs f1 hw
  refine after_let (hG.normal hkn hm) hv (hG.does ?_ hk hS hkn hm f2 hd E)
  refine hA.declare (U := c.unset.filter (· != x)) hx hS' hl hn he (fun z hz => ?_) fun _ u hu => hl' u hu ▸ sv
  simp [hz]
theorem stLater_normal (hG : GoOk W K M f go) (hk : ∀ c b, k c = some b → Normal b) (h : stLater go c last later x t rest k = some b) : Normal b := by
  simp only [stLater, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, h, rfl⟩ := h; exact normal_after (hG.normal hk h)
theorem stLater_ok (hG : GoOk W K M f go) (hA : At W S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more → k = done) (hS : ∀ x ∈ sets rest, x ∈ S)
    (hkn : ∀ c b, k c = some b → Normal b) (h : stLater go c last later x t rest k = some b) (hf : Free (names γ) (usesB · b))
    (hx : c.vars.lookup x = none) (hS' : x ∈ ρ0.map (·.1) → x ∈ S) (hl : ∀ z, z ≠ x → ρ'.lookup z = ρ.lookup z)
    (hn : (ρ'.map (·.1)).Nodup) (he : ∃ E, ρ'.map (·.1) = E ++ ρ.map (·.1)) (hd : DSs K ρ' rest o)
    (E : ∀ c', Under c c' → (∀ z, z ≠ x → c'.vars.lookup z = c.vars.lookup z) → Ends W M f S c0 ρ0 σ0 c' last rest k Q o) : Runs M σ b Q := by
  simp only [stLater, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨bm, hm, rfl⟩ := h
  obtain ⟨f1, f2⟩ := free_after.1 hf
  have hD : At W S c0 ρ0 σ0 { (c.declare x t).1 with unset := x :: (c.declare x t).1.unset } ρ' (((c.declare x t).2, .unit) :: σ) γ :=
    hA.declare hx hS' hl hn he (fun z hz => by simp [hz, Cx.declare, Cx.forget]) fun h => by simp at h
  refine after_decl (hG.normal hkn hm) (hG.does hD hk hS hkn hm f2 hd (E _ ?_ fun z hz => look_cons_ne hz))
  have hD' := (At.start hA.ghost).declare (S := x :: S) (ρ' := ρ') (t := t) (v := .unit) (U := x :: (c.declare x t).1.unset) hx (fun _ => .head _) hl hn he (fun z hz => by simp [hz, Cx.declare, Cx.forget]) fun h => by simp at h
  exact hD'.under

theorem stSet_normal (hG : GoOk W K M f go) (hk : ∀ c b, k c = some b → Normal b) {e} (h : stSet r go c last later x e rest k = some b) : Normal b := by
  unfold stSet at h; split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h; trivial
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, h, rfl⟩ := h; exact normal_after (hG.normal hk h)
  · cases h
theorem stSet_ok (hr : Good W K M r) (hG : GoOk W K M f go) (hA : At W S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more → k = done) {e} (hS : ∀ z ∈ sets (.set x e :: rest), z ∈ S)
    (hkn : ∀ c b, k c = some b → Normal b) (h : stSet r go c last later x e rest k = some b) (hf : Free (names γ) (usesB · b))
    (hw : DEv K ρ e w) (hd : DSs K (ρ.set x w) rest o) (E : Ends W M f S c0 ρ0 σ0 c last (.set x e :: rest) k Q o) : Runs M σ b Q := by
  have hxS : x ∈ S := hS x (by simp [sets, sets1])
  have hS2 : ∀ x ∈ sets rest, x ∈ S := fun x hx => hS x (by rw [sets]; exact List.mem_append_right _ hx)
  unfold stSet at h; split at h
  · rename_i t hg hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s, hs, rfl⟩ := h
    split at hg <;> try cases hg
    rename_i hrest; have hrest := List.isEmpty_iff.1 hrest; subst hrest
    have hl : last = .gives x t := by
      unfold Tail.gave at hg; split at hg
      · split at hg <;> cases hg; rename_i e; rw [e]
      · cases hg
    simp only [uses_gives] at hf
    obtain ⟨v, hv, sv⟩ := ghost_ev hA.ghost hr hs hf hw
    cases hd
    refine .gives (evals_runs hv (E.2 x t v w σ hl (fun u hu => ?_) sv ?_ (by simp)))
    · rw [jset_look, ite_eq_left rfl] at hu
      cases hl : ρ.lookup x with
      | none => rw [hl] at hu; cases hu
      | some => rw [hl] at hu; cases hu; rfl
    · refine hA.since.own (x := x) (fun _ => hxS) (by rw [jset_names]; exact hA.state.once) ⟨[], by rw [jset_names]; rfl⟩ (fun z hz => by rw [jset_look, ite_eq_right hz]) ?_
      cases e : c0.vars.lookup x with
      | none => rfl
      | some p => rw [hA.under.vars _ _ e] at hx; cases hx
  · rename_i y t hg hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s, hs, bm, hm, rfl⟩ := h
    obtain ⟨f1, f2⟩ := free_after.1 hf
    simp only [uses1] at f1
    have f1 := (Free.or.1 f1).2
    obtain ⟨v, hv, sv⟩ := ghost_ev hA.ghost hr hs f1 hw
    have hb := hA.state.bound _ _ _ hx; rw [hA.ghost.look hx] at hb
    have hyγ : y ∉ γ.map (·.1) := fun h => (hA.ghost.clear y h).2 x t hx
    have hu : Under c (c.forget x) := ⟨fun _ _ h => h, fun _ h => h, fun z _ h => List.contains_iff_mem.2 (List.mem_filter.1 (List.contains_iff_mem.1 h)).1,
      fun _ _ _ h h' => by rw [show c.vars.lookup _ = _ from h] at h'; cases h'⟩
    have hA' : At W S c0 ρ0 σ0 (c.forget x) (ρ.set x w) (Model.set σ y v) γ := by
      refine ⟨⟨(state_set hA.state hx sv).congr fun z => ?_, hA.ghost.clear⟩, hA.since.set hA.under hA.ghost hA.used hx hxS sv, hA.under.trans hu, hA.used⟩
      rw [set_look, lookup_append, set_look, look_app hyγ]
      by_cases hz : z = y
      · subst hz; rw [look_none hyγ]; simp
      · simp only [ite_eq_right hz, lookup_append]
    refine after_assign (hG.normal hkn hm) hv hb (hG.does hA' hk hS2 hkn hm f2 hd (E.rest hu ?_ ?_))
    · intro _ z hz _
      simp only [giving1, beq_iff_eq] at hz; subst hz
      rw [Bool.eq_false_iff]; intro h
      have := (List.mem_filter.1 (List.contains_iff_mem.1 h)).2; simp at this
    · rintro rfl z t' rfl
      rw [giving1, beq_eq_false_iff_ne]; rintro rfl
      simp [Tail.gave] at hg
  · cases h
end Leanto.Backend.Rust.Tree
