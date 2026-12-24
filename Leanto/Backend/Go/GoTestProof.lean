import Leanto.Backend.Go.GoStepProof
/-!
# Tests, and names for values whose constructor is known

`y := e.(T)` before the statements that use `y`, and `if y, ok := e.(T); ok`.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Leanto.Backend.TypeScript (leaves leavesS leavesC)
open Leanto.Backend.Go (Data Kind)
open Check.Read Model
attribute [local instance] goLang

variable [JHost] {W : W} {N : Names} {K : Calls} {M : Module} {c c' c1 : Cx} {ρ ρ' ρ1 : JEnv} {σ σ' σ1 : Model.Env} {T t : Ty} {d : Data} {w : J} {v u : Val} {x y k : String}
  {S : List String} {G : String → Bool} {last : Bool} {b rest : List JS} {o : Verification.Out} {r' : Ctl} {ss : Code} {r : Rec} {go : Go} {e : JE} {s s' : Tree.Out}

/-! ## Running -/

section
omit [JHost]
theorem run_decl {n : String} {x : X} (h : Evals M σ x v) (hv : held v = some v) (hy : y ≠ "_") : Gives (stmt · M σ (.decl y n (some x))) (.next ((y, v) :: σ)) :=
  (Gives.map (k := fun v => Ctl.next ((y, v) :: σ)) (h.bind (k := fun _ => held) (.const hv))).succ fun _ => by rw [stmt]; simp only [hy, ite_false]
theorem run_if {x : X} {a b : Code} {tt : Bool} (h : Evals M σ x (.bool tt)) (h' : Gives (stmts · M σ (if tt then a else b)) r') :
    Gives (stmt · M σ (.ifS x a b)) (Ctl.leave σ r') := by
  have hx : ∀ e ts z, x ≠ .isA e ts (some z) := by
    rintro e ts z rfl
    obtain ⟨n, h⟩ := h
    have := h (n + 1) (by omega); simp [eval] at this
  refine (h.bind (k := fun n v => match v with
      | .bool true => (stmts n M σ a).map (Ctl.leave σ) | .bool false => (stmts n M σ b).map (Ctl.leave σ) | _ => none) ?_).succ fun n => ?_
  · cases tt; exact Gives.map h'; exact Gives.map h'
  · rw [stmt.eq_def]; dsimp only
    cases x with
    | isA e ts z => cases z with | none => rfl | some z => exact absurd rfl (hx e ts z)
    | _ => rfl
theorem run_is {x : X} {ts : List String} {a b : Code} {is : Bool} (h : Evals M σ x u) (hi : isOf u ts = some is)
    (h' : Gives (stmts · M ((y, if is then u else .unset) :: σ) (if is then a else b)) r') : Gives (stmt · M σ (.ifS (.isA x ts (some y)) a b)) (Ctl.leave σ r') := by
  refine (h.bind (k := fun n v => (isOf v ts).bind fun is =>
      if is then (stmts n M ((y, v) :: σ) a).map (Ctl.leave σ) else (stmts n M ((y, .unset) :: σ) b).map (Ctl.leave σ)) ?_).succ fun n => by rw [stmt]
  rw [hi]; cases is; exact Gives.map h'; exact Gives.map h'
theorem run_block {a : Code} (h : Gives (stmts · M σ a) r') : Gives (stmt · M σ (.block a)) (Ctl.leave σ r') :=
  (Gives.map h).succ fun _ => by rw [stmt]
end

/-! ## What is known -/

section
omit [JHost]
theorem data_w (h : c.w = W) (t : Ty) : c.data t = W.data t := by rw [← h]; cases t <;> rfl
theorem keeps_eq {p : Option Code} (h : (p >>= keeps y) = some ss) : p = some ss ∧ putsS y ss = false := by
  obtain ⟨a, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  unfold keeps at h2; split at h2; cases h2
  rename_i hp; cases h2; exact ⟨h1, by simpa using hp⟩
theorem At.wide (hs : At W N c ρ σ) {l : List String} (hl : ∀ y ∈ c.taken, y ∈ l) : At W N { c with taken := l } ρ σ :=
  ⟨{ hs.state with
      reserved := fun y h => hl y (hs.state.reserved y h)
      used := fun x y t h => ⟨hl y (hs.state.used x y t h).1, (hs.state.used x y t h).2⟩
      still := fun p t k y h => ⟨hl y (hs.state.still p t k y h).1, (hs.state.still p t k y h).2⟩ },
    { hs.fit with taken := fun x y t h => ⟨hl y (hs.fit.taken x y t h).1, (hs.fit.taken x y t h).2⟩ }, hs.bound⟩
theorem At.fresh (hs : At W N c ρ σ) {x} : c.free c.taken x ∉ c.taken ∧ c.free c.taken x ≠ "_" :=
  ⟨hs.state.free _ _, fun e => hs.state.free c.taken x (by rw [e]; exact hs.state.reserved _ (lits (by simp)))⟩
theorem At.one (hs : At W N c ρ σ) (hy : y ∉ c.taken) : At W N c ρ ((y, u) :: σ) := hs.more ⟨[(y, u)], rfl, by simpa using hy⟩
theorem Ok.one (hs : At W N c ρ σ) (hy : y ∉ c.taken) (h : Ok W T last c1 S G ρ ((y, u) :: σ) o r') (hv : c1.vars = c.vars) (hu : c1.unset = c.unset)
    (hf : ∀ f ∈ c.facts, f ∈ c1.facts) : Ok W T last c S G ρ σ o r' := .new (new := [(y, u)]) hs (by simpa using hy) h hv hu hf
end
/-- A value whose constructor is known gets a name. -/
theorem At.fact (hs : At W N c ρ σ) {p} (hy : y ∉ c.taken) (he : DEv K ρ e w) (hp : key e = some p) (hv : Same W t w v) (hd : W.data t = some d) (hi : Is d k w) :
    At W N { c with facts := (p, t, k, some y) :: c.facts, taken := y :: c.taken } ρ ((y, v) :: σ) := by
  have hl := (key_look he hp).2
  have h1 := (hs.one (u := v) hy).wide (l := y :: c.taken) fun _ h => .tail _ h
  have hs' := h1.state
  refine ⟨{ hs' with facts := ?_, named := ?_, still := ?_ }, { h1.fit with facts := ?_ }, h1.bound⟩
  · intro p' t' k' y' hm w' v' d' a b e'
    rcases List.mem_cons.1 hm with h | h
    · cases h; rw [hl] at a; cases a; rw [hd] at b; cases b; exact hi
    · exact hs'.facts p' t' k' y' h w' v' d' a b e'
  · intro p' t' k' y' hm w' a
    rcases List.mem_cons.1 hm with h | h
    · cases h; rw [hl] at a; cases a; exact ⟨v, look_cons_eq, hv⟩
    · exact hs'.named p' t' k' y' h w' a
  · intro p' t' k' y' hm
    rcases List.mem_cons.1 hm with h | h
    · cases h; exact ⟨.head _, fun x t' h => hy (hs.state.used x y t' h).1⟩
    · exact hs'.still p' t' k' y' h
  · intro p' t' k' y' hm
    rcases List.mem_cons.1 hm with h | h
    · cases h; exact fun x t' h => hy (hs.fit.taken x y t' h).1
    · exact h1.fit.facts p' t' k' y' h
omit [JHost] in
theorem learn_keeps : ∀ {e : JE} {c : Cx} {b}, Tree.Cx.w (c.learn b e) = c.w ∧ (∀ f ∈ c.facts, f ∈ (c.learn b e).facts) ∧ ∀ p t k y, (p, t, k, some y) ∈ (c.learn b e).facts → (p, t, k, some y) ∈ c.facts
  | .and x y, c, b => by
    simp only [Cx.learn]; split
    · obtain ⟨a1, a2, a3⟩ := learn_keeps (e := y) (c := c.learn true x) (b := true); obtain ⟨b1, b2, b3⟩ := learn_keeps (e := x) (c := c) (b := true)
      exact ⟨a1.trans b1, fun f h => a2 f (b2 f h), fun p t k y h => b3 _ _ _ _ (a3 _ _ _ _ h)⟩
    · exact ⟨rfl, fun _ h => h, fun _ _ _ _ h => h⟩
  | .or x y, c, b => by
    simp only [Cx.learn]; split
    · exact ⟨rfl, fun _ h => h, fun _ _ _ _ h => h⟩
    · obtain ⟨a1, a2, a3⟩ := learn_keeps (e := y) (c := c.learn false x) (b := false); obtain ⟨b1, b2, b3⟩ := learn_keeps (e := x) (c := c) (b := false)
      exact ⟨a1.trans b1, fun f h => a2 f (b2 f h), fun p t k y h => b3 _ _ _ _ (a3 _ _ _ _ h)⟩
  | .not e, c, b => by simp only [Cx.learn]; exact learn_keeps (e := e)
  | .var _, _, _ | .big .., _, _ | .num .., _, _ | .str _, _, _ | .bool _, _, _ | .null, _, _ | .obj .., _, _
  | .arr _, _, _ | .spread .., _, _ | .mem .., _, _ | .idx .., _, _ | .cond .., _, _ | .call .., _, _
  | .prim .., _, _ | .host .., _, _ | .isNull _, _, _ | .ncmp .., _, _ | .eqs .., _, _ => ⟨rfl, fun _ h => List.mem_append_right _ h, fun _ _ _ _ h => learn'_named h⟩
theorem At.learn (hs : At W N c ρ σ) {b} (h : DEv K ρ e (.bool b)) : At W N (c.learn b e) ρ σ := by
  obtain ⟨h1, h2, _⟩ := learn_rest (e := e) (c := c) (b := b)
  obtain ⟨_, _, h3⟩ := learn_keeps (e := e) (c := c) (b := b)
  exact ⟨learn_ok hs.state h, ⟨by rw [h1]; exact hs.fit.names, hs.fit.apart, by rw [h2]; exact hs.fit.taken, fun p t k y hm => hs.fit.facts p t k y (h3 _ _ _ _ hm)⟩,
    by rw [h1]; exact hs.bound⟩

omit [JHost] in
theorem is_ctor (hW : W.ok = true) (hv : Same W t w v) (hd : W.data t = some d) (hu : d.shape = .union) (hi : Is d k w) : isOf v [W.ctor d k] = some true := by
  obtain ⟨k', fs, js, vs, _, _, _, rfl, h3⟩ := is_union hW hv hd (plain_of hW hd (by rw [hu]; nofun)) hu
  have := (h3 k).1 hi; subst this
  simp [isOf]

/-! ## Names before statements -/

theorem settle_ok (hq : ∀ c t e, Quiet (r c false t e)) (hr : Good W K M r) (hgo : GoOk W N K M T go) (hw : c.w = W) : ∀ {es c' seen ss}, settle r go c last b c' seen es = some ss →
    (∀ e ∈ es, ∃ w, DEv K ρ e w) → Right W N K M T c' last b ρ ss
  | [], c', seen, ss, h, _ => by unfold settle at h; exact hgo _ _ _ _ _ h
  | e :: es, c', seen, ss, h, he => by
    have ih := fun {c' seen ss} (h : settle r go c last b c' seen es = some ss) => settle_ok hq hr hgo hw h fun e h => he e (.tail _ h)
    unfold settle at h
    split at h
    · rename_i p t hp ht
      split at h
      · rename_i d hd
        rw [data_w hw] at hd
        split at h; · exact ih h
        rename_i hg; simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hg
        obtain ⟨⟨_, hu⟩, _⟩ := hg
        split at h; · exact ih h
        rename_i k n hk
        simp only [Option.bind_eq_bind] at h
        obtain ⟨⟨x, s'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ss', h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨h1, hput⟩ := keeps_eq h1
        intro σ o hs hD
        obtain ⟨w, hw'⟩ := he e (.head _)
        obtain ⟨hy, hy'⟩ := hs.fresh (x := c.hint e)
        -- its value
        have val : ∀ x s', r c' false t e { taken := c'.taken } = some (x, s') → ∃ v, Evals M σ x v ∧ Same W t w v := by
          intro x s' h
          obtain ⟨σ', v, a, b, d⟩ := hr c' false t e _ ρ σ w hs.state (fun _ h => h) hw' x s' h
          have := hq _ _ _ _ _ _ h; subst this
          obtain ⟨new, h1, h2⟩ := a.runs
          have : new = [] := by simpa using h1
          subst this; cases h2
          exact ⟨v, b.now, d⟩
        have run : ∀ v, Same W t w v → ∃ r, Gives (stmts · M ((c'.free c'.taken (c.hint e), v) :: σ) ss') r ∧ Ok W T last c' (sets b) (giving · b) ρ σ o r := by
          intro v hv
          have hi := known_ok hs.state hd (.inr ⟨plain_of hs.state.ok hd (by rw [hu]; nofun), hu⟩) hv hw' hk
          obtain ⟨r, a, b⟩ := ih h1 _ o (hs.fact hy hw' hp hv hd hi) hD
          exact ⟨r, a, b.one hs hy rfl rfl fun _ h => .tail _ h⟩
        obtain ⟨v, hx, hv⟩ := val x s' h2
        obtain ⟨r, a, b⟩ := run v hv
        dsimp only at h
        split at h
        · cases h
          have hi := known_ok hs.state hd (.inr ⟨plain_of hs.state.ok hd (by rw [hu]; nofun), hu⟩) hv hw' hk
          refine ⟨r, stmts_cons (run_decl (ev_cast hx ?_) hv.held hy') a, b⟩
          rw [show c.ctor d k = W.ctor d k by rw [← hw]; rfl]; exact is_ctor hs.state.ok hv hd hu hi
        · rename_i hno; cases h
          exact unused_ok (by simpa using hno) hput a b
      · exact ih h
    · exact ih h

/-- What a test says is about values that there are. -/
theorem told_values (hs : State W c ρ σ) {q b} (h : DEv K ρ q (.bool b)) : ∀ e ∈ ((says b q).1 ++ (says b q).2).map (·.1), ∃ w, DEv K ρ e w := by
  intro e he
  obtain ⟨h1, h2⟩ := says_ok (c := c) h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨w, h, _⟩ := hs.kinds.tests (h1 p hp); exact ⟨w, h⟩
  · obtain ⟨w, h, _⟩ := hs.kinds.tests (h2 p hp); exact ⟨w, h⟩
theorem learn_all : ∀ {qs : List (Bool × JE)} {c : Cx}, At W N c ρ σ → (∀ p ∈ qs, DEv K ρ p.2 (.bool p.1)) →
    let c' : Cx := qs.foldl (fun c (v, q) => c.learn v q) c
    At W N c' ρ σ ∧ c'.vars = c.vars ∧ c'.unset = c.unset ∧ Tree.Cx.w c' = c.w ∧ ∀ f ∈ c.facts, f ∈ c'.facts
  | [], c, hs, _ => ⟨hs, rfl, rfl, rfl, fun _ h => h⟩
  | (b, q) :: qs, c, hs, h => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := learn_all (qs := qs) (hs.learn (h _ (.head _))) fun p hp => h p (.tail _ hp)
    obtain ⟨b1, _, b2⟩ := learn_rest (e := q) (c := c) (b := b)
    obtain ⟨b3, b4, _⟩ := learn_keeps (e := q) (c := c) (b := b)
    exact ⟨a1, a2.trans b1, a3.trans b2, a4.trans b3, fun f hf => a5 f (b4 f hf)⟩
omit [JHost] in
theorem Ok.same (hs : At W N c ρ σ) (h : Ok W T last c1 S G ρ σ o r') (hv : c1.vars = c.vars) (hu : c1.unset = c.unset) (hf : ∀ f ∈ c.facts, f ∈ c1.facts) :
    Ok W T last c S G ρ σ o r' := .new (new := []) hs nofun h hv hu hf
/-- The statements where some tests came out as said. -/
theorem assuming_ok (hq : ∀ c t e, Quiet (r c false t e)) (hr : Good W K M r) (hgo : GoOk W N K M T go) {qs} (h : assuming r go c last qs b = some ss)
    (h' : ∀ p ∈ qs, DEv K ρ p.2 (.bool p.1)) : Right W N K M T c last b ρ ss := by
  intro σ o hs hd
  obtain ⟨a1, a2, a3, a4, a5⟩ := learn_all hs h'
  unfold assuming at h
  obtain ⟨r, h1, h2⟩ := settle_ok hq hr hgo hs.state.w h (fun e he => by
    obtain ⟨p, hp, he⟩ := List.mem_flatMap.1 he
    exact told_values hs.state (h' p hp) e he) σ o a1 hd
  exact ⟨r, h1, h2.same hs a2 a3 a5⟩

section
variable {α β : Type} {s s' : Tree.Out}
omit [JHost]
theorem of_bind {o : Option α} {q : α → Tree.G β} {y} : (of o >>= q) s = some (y, s') ↔ ∃ a, o = some a ∧ q a s = some (y, s') := by
  rw [bind_eq]; constructor
  · rintro ⟨a, s₁, h, h'⟩; have h := of_eq.1 h; exact ⟨a, h.1, h.2 ▸ h'⟩
  · rintro ⟨a, h, h'⟩; exact ⟨a, s, of_eq.2 ⟨h, rfl⟩, h'⟩
theorem get_bind {q : Tree.Out → Tree.G β} {y} (h : (get >>= q : Tree.G β) s = some (y, s')) : q s s = some (y, s') := h
end

/-! ## `if` -/

/-- `if q { a } else { b }` does what the branch that `q` chooses does. -/
theorem test_ok (hq : ∀ c t e, Quiet (r c false t e)) (hr : Good W K M r) (hgo : GoOk W N K M T go) {q : JE} {a b' : List JS} {bs : Code} {st : Check.Read.S} {tt : Bool}
    (h : test r go c q a bs s = some (st, s')) (hb : tt = false → ∀ σ, At W N c ρ σ → ∃ r, Gives (stmts · M σ bs) r ∧ Ok W T false c (sets b') (giving · b') ρ σ o r) (hs : At W N c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken)
    (hv : DEv K ρ q (.bool tt)) (hd : DSs K ρ (if tt then a else b') o) :
    ∃ σ' r, Step M s s' σ σ' ∧ Gives (stmt · M σ' st) r ∧
      Ok W T false c (sets (if tt then a else b')) (giving · (if tt then a else b')) ρ σ' o r := by
  have plain : ∀ {st s'}, (do
      let x ← r c true boolTy q
      let taken := (← get).taken
      let a ← of (assuming r go { c with taken } false [(true, q)] a)
      pure (.ifS x a bs) : G Check.Read.S) s = some (st, s') → ∃ σ' r, Step M s s' σ σ' ∧ Gives (stmt · M σ' st) r ∧
      Ok W T false c (sets (if tt then a else b')) (giving · (if tt then a else b')) ρ σ' o r := by
    intro st s' h
    obtain ⟨x, s₁, h1, h⟩ := bind_eq.1 h
    obtain ⟨a', h3, h⟩ := of_bind.1 (get_bind h)
    obtain ⟨rfl, rfl⟩ := pure_eq.1 h
    obtain ⟨σ', v, st, hx, hsv⟩ := hr c true boolTy q s ρ σ _ hs.state hl hv x _ h1
    obtain ⟨_, e, rfl⟩ := same_boolTy hs.state.ok hsv
    cases e
    have hs1 := hs.more (st.more.less hl)
    cases tt with
    | true =>
      obtain ⟨r, h4, h5⟩ := assuming_ok (ρ := ρ) hq hr hgo h3 (by simpa using hv) σ' o (hs1.wide fun y hy => st.taken y (hl y hy)) hd
      exact ⟨σ', _, st, run_if hx.now h4, (h5.same hs1 rfl rfl fun _ h => h).leave⟩
    | false =>
      obtain ⟨r, h4, h5⟩ := hb rfl σ' hs1
      exact ⟨σ', _, st, run_if hx.now h4, h5.leave⟩
  unfold test at h
  dsimp only at h
  split at h
  · rename_i e n
    obtain ⟨t, ht, h⟩ := of_bind.1 h
    obtain ⟨d, hD, h⟩ := of_bind.1 h
    obtain ⟨p, hp, h⟩ := of_bind.1 h
    split at h; · exact plain h
    split at h; · exact (none_eq.1 h).elim
    rename_i hn
    obtain ⟨x, s₁, h1, h⟩ := bind_eq.1 h
    obtain ⟨a', ha, h⟩ := of_bind.1 h
    obtain ⟨ha, hput⟩ := keeps_eq ha
    obtain ⟨rfl, rfl⟩ := pure_eq.1 h
    have := hq _ _ _ _ _ _ h1; subst this
    rw [hs.state.data] at hD
    obtain ⟨hy, _⟩ := hs.fresh (x := c.hint e)
    generalize c.free c.taken (c.hint e) = y at *
    generalize hj : J.bool tt = j at hv
    cases hv with | eqs hv => cases hv with | mem he ho =>
    cases hj
    obtain ⟨σ', v, st, hx, hsv⟩ := hr c false t e _ ρ σ _ hs.state hl he x _ h1
    have hs1 := hs.more (st.more.less hl)
    obtain ⟨hpl, hu⟩ := tag_tagged hs.state.ok hsv hD rfl ho
    obtain ⟨k', fs, js, vs, h2, _, e', rfl, hi⟩ := is_union hs.state.ok hsv hD hpl hu
    cases e'; simp [List.lookup] at ho; subst ho
    have hk : n ∈ d.ctors.map (·.1) := by
      obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 (by rw [Option.isNone_iff_eq_none] at hn; exact hn); exact List.mem_map_of_mem (f := (·.1)) (lookup_mem hf)
    have hk' := List.mem_map_of_mem (f := (·.1)) (lookup_mem h2)
    have his : isOf (Val.data (W.ctor d k') ((fs.map (W.field ·.1)).zip vs)) [c.ctor d n] = some (decide (k' = n)) := by
      rw [hs.state.ctor]
      simp only [isOf, List.contains_cons, List.contains_nil, Bool.or_false, Option.some.injEq]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun e => ctor_inj hs.state.ok hD hk' hk e, fun e => by rw [e]⟩
    by_cases hkn : k' = n
    · subst hkn
      simp only [decide_true, ite_true] at hd his ⊢
      obtain ⟨r, h4, h5⟩ := hgo _ _ _ _ ρ ha _ o (hs1.fact hy he hp hsv hD ((hi _).2 rfl)) hd
      have h6 := h5.one hs1 hy rfl rfl fun _ h => .tail _ h
      split
      · exact ⟨σ', _, st, run_block (gives_one (run_is hx.now his h4)), h6.leave.leave⟩
      · rename_i hno
        obtain ⟨r, h4, h5⟩ := unused_ok (by simpa using hno) hput h4 h6
        exact ⟨σ', _, st, run_block (gives_one (run_if (ev_is hx.now his) h4)), h5.leave.leave⟩
    · simp only [hkn, decide_false, Bool.false_eq_true, ite_false] at hd his hb ⊢
      split
      · obtain ⟨r, h4, h5⟩ := hb trivial _ (hs1.one (u := .unset) hy)
        exact ⟨σ', _, st, run_block (gives_one (run_is hx.now his h4)), (h5.one hs1 hy rfl rfl fun _ h => h).leave.leave⟩
      · obtain ⟨r, h4, h5⟩ := hb trivial _ hs1
        exact ⟨σ', _, st, run_block (gives_one (run_if (ev_is hx.now his) h4)), h5.leave.leave⟩
  · exact plain h

end Leanto.Backend.Go.Tree
