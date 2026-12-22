import Leanto.Backend.Rust.RustStepProof
/-!
# Blocks, `if`, and variables that a statement gives their value

Like RustStepProof.lean, of the statements that have others in them.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Leanto.Backend.TypeScript (leaves leavesS leavesC)
open Read (RE St B Pat blockLike)
open Model
attribute [local instance] rustLang

variable [JHost] {W : W} {K : Calls} {M : Module} {f : F} {S S' : List String} {c c' c0 : Cx} {ρ ρ' ρ0 ρ1 : JEnv} {σ σ' σ0 σ1 γ γ' : Model.Env}
  {t : Ty} {w : J} {v : Val} {x y : String} {Q Qi : Ctl → Prop} {k : Rest} {last la : Tail} {later later' : String → Bool} {b : B} {ss rest : List JS} {o o' : Out}
  {r : Rec} {go : Go}

/-! ## Statements that leave -/

omit [JHost] in
theorem leaves_look {cs : List (String × List JS)} {s b} (h : cs.lookup s = some b) (hl : leavesC cs = true) : leaves b = true := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    obtain ⟨n, c⟩ := c
    simp only [leavesC, Bool.and_eq_true] at hl
    simp only [List.lookup] at h; split at h
    · cases h; exact hl.1
    · exact ih h hl.2
theorem dsel_leaves {s b} (h : DSel K ρ s b) (hl : leavesS s = true) : leaves b = true := by
  cases h with
  | block => simpa only [leavesS] using hl
  | @ifS _ _ t => simp only [leavesS, Bool.and_eq_true] at hl; cases t; exact hl.2; exact hl.1
  | @switch _ _ s cs d =>
    simp only [leavesS, Bool.and_eq_true] at hl
    cases hc : cs.lookup s with
    | none => exact hl.2
    | some b => exact leaves_look hc hl.1
theorem no_next {ρ ss o} : DSs K ρ ss o → leaves ss = true → ∀ {ρ'}, o ≠ .next ρ'
  | .nil, h, _ => by simp only [leaves, Bool.false_eq_true] at h
  | .const _ hs, h, _ | .decl hs, h, _ | .set _ hs, h, _ => no_next hs (by simpa only [leaves, leavesS, Bool.false_or] using h)
  | .ret _, _, _ | .cont, _, _ | .subRet _ _, _, _ | .subCont _ _, _, _ => nofun
  | .subNext sel hb hs, h, _ => by
    simp only [leaves, Bool.or_eq_true] at h
    rcases h with h | h
    · exact absurd rfl (no_next hb (dsel_leaves sel h))
    · exact no_next hs h
/-- What is asked of a scope that leaves, after which nothing comes. -/
theorem leave_ends {s : JS} {rest : List JS} {bd ci} (hA : At W S c0 ρ0 σ0 c ρ σ γ) (hS : ∀ x ∈ sets1 s, x ∈ S)
    (hs : Seq K ρ rest (Verification.pop ρ) o o') (hn : ∀ ρ', o' ≠ .next ρ') (E : Ends W M f S c0 ρ0 σ0 c last (s :: rest) k Q o)
    (q1 : ∀ v, Q (.ret v) → Qi (.ret v)) (q2 : ∀ σ1, Q (.cont (Model.pop σ σ1)) → Qi (.cont σ1)) :
    Ends W M f (sets1 s) c ρ σ ci .more bd done Qi o' := by
  cases o' with
  | ret w => cases hs; exact fun v hv => ⟨q1 v (E v hv).1, nofun⟩
  | cont ρ' => cases hs; exact fun σ1 h1 => ⟨q2 σ1 (E _ (hA.since.scope hA.under hA.used hS h1 (.inr rfl))).1, nofun⟩
  | next ρ' => exact absurd rfl (hn ρ')

/-! ## Where tests came out as said -/

theorem assuming_normal (hG : GoOk W K M f go) (hk : ∀ c b, k c = some b → Normal b) {qs bd} (h : assuming r go c last later qs bd k = some b) : Normal b :=
  settle_normal (fun _ _ h => hG.normal hk h) h
theorem assuming_ok (hr : Good W K M r) (hG : GoOk W K M f go) (hA : At W S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more → k = done) {bd} (hS : ∀ x ∈ sets bd, x ∈ S)
    (hkn : ∀ c b, k c = some b → Normal b) {qs} (hq : Gave K ρ qs) (h : assuming r go c last later qs bd k = some b) (hf : Free (names γ) (usesB · b))
    (hd : DSs K ρ bd o) (E : Ends W M f S c0 ρ0 σ0 c last bd k Q o) : Runs M σ b Q := by
  obtain ⟨hL, h1, h2, h3⟩ := hA.learns hq
  have hu : Under c (learnAll c qs) := .of ⟨h1, h2, h3⟩
  refine settle_ok hr (fun _ _ h => hG.normal hkn h) (c2 := learnAll c qs) (fun t => hA.state.data t)
    (fun c1 b1 σ1 γ1 hb1 hA1 hf1 hu1 hv1 _ => hG.does hA1 hk hS hkn hb1 hf1 hd (E.more (hu.trans hu1) (hv1.trans h1))) hL .refl rfl rfl (fun e he => ?_) h hf
  obtain ⟨p, hp, he⟩ := List.mem_flatMap.1 he
  exact told_ok hA.state (hq p hp) e he

/-! ## `if` -/

theorem bool_ev (hW : W.ok = true) (h : Ghost W c ρ σ γ) (hr : Good W K M r) {q x b} (hx : r c boolTy q = some x) (hf : Free (names γ) (uses · x)) (hw : DEv K ρ q (.bool b)) :
    Evals M σ x (.bool b) := by
  obtain ⟨v, a, s⟩ := ghost_ev h hr hx hf hw
  obtain ⟨b', e, rfl⟩ := same_boolTy hW s; cases e; exact a
omit [JHost] in
theorem test_like {names p x q a a'} {s : St} (h : testOf names p x q a a' = some s) : ∃ e, s = .run e ∧ blockLike e = true := by
  unfold testOf at h; split at h
  · cases h; exact ⟨_, rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, rfl, rfl⟩
/-- What `testOf` writes does what the branch taken does. -/
theorem testOf_ok {names' p q a a' u} {e : RE} {D : List String} {x : RE} (h : testOf names' p x q a a' = some (.run e)) (hf : Free D (uses · e))
    (hx : Free D (uses · x) → Evals M σ x v) (hq : ∀ x', q = some x' → Free D (uses · x') → Evals M σ x' (.bool u)) (hp : u = false → Pat.run v p = some none)
    (ha : u = true → Free D (usesB · a) → ∃ new, Pat.run v p = some (some new) ∧ (names' = false → new = []) ∧ Runs M (new ++ σ) a fun r => Q (r.leave σ))
    (hb : u = false → Free D (usesE · a') → RunsO M σ a' Q) : RunsE M σ e Q := by
  unfold testOf at h; split at h
  · cases h
    simp only [uses] at hf
    obtain ⟨f1, f3⟩ := Free.or.1 hf; obtain ⟨f1, f2⟩ := Free.or.1 f1
    cases u with
    | true =>
      obtain ⟨new, h1, _, h2⟩ := ha rfl f2
      exact ifLet_runs (hx f1) h1 (fun _ e => by cases e; exact h2) nofun
    | false => exact ifLet_runs (hx f1) (hp rfl) nofun fun _ => hb rfl f3
  · rename_i hn
    obtain ⟨x', h1, e⟩ := Option.map_eq_some_iff.1 h; cases e
    simp only [uses] at hf
    obtain ⟨f1, f3⟩ := Free.or.1 hf; obtain ⟨f1, f2⟩ := Free.or.1 f1
    refine if_runs (hq x' h1 f1) (fun hu => ?_) fun hu => hb hu f3
    obtain ⟨new, _, h1, h2⟩ := ha hu f2
    rw [h1 (by simpa using hn)] at h2; exact h2

/-- The post-condition of a branch, `bm` being what comes after the `if`. -/
def Branch (M : Module) (bm : B) (Q : Ctl → Prop) (σ : Model.Env) (r : Ctl) : Prop := Go' M bm Q (r.leave σ)
section
variable {q : JE} {a bb : List JS} {tt : Bool}
omit [JHost] in
theorem if_gives {z} (h : giving1 z (.ifS q a bb) = true) : giving z (if tt then a else bb) = true := by
  simp only [giving1, Bool.and_eq_true] at h; cases tt; exact h.2; exact h.1
omit [JHost] in
theorem if_sets : (∀ x ∈ sets a, x ∈ sets1 (.ifS q a bb)) ∧ ∀ x ∈ sets bb, x ∈ sets1 (.ifS q a bb) := by
  constructor <;> intro x hx <;> simp only [sets1, List.mem_append]; exact .inl hx; exact .inr hx
/-- What is known where `if q a bb` and then `rest` are run, `q` giving `tt`. -/
structure IfAt (W : Tree.W) (K : Calls) (M : Module) (f : F) (go : Go) (S : List String) (c0 : Cx) (ρ0 : JEnv) (σ0 : Model.Env) (c : Cx) (ρ : JEnv) (σ γ : Model.Env)
    (last : Tail) (k : Rest) (Q : Ctl → Prop) (q : JE) (a bb rest : List JS) (tt : Bool) (o' o : Out) : Prop where
  at' : At W S c0 ρ0 σ0 c ρ σ γ
  hlast : last ≠ .more → k = done
  hsets : ∀ x ∈ sets (.ifS q a bb :: rest), x ∈ S
  hnorm : ∀ c b, k c = some b → Normal b
  test : DEv K ρ q (.bool tt)
  body : DSs K ρ (if tt then a else bb) o'
  seq : Seq K ρ rest (Verification.pop ρ) o o'
  ends : Ends W M f S c0 ρ0 σ0 c last (.ifS q a bb :: rest) k Q o
variable (h : IfAt W K M f go S c0 ρ0 σ0 c ρ σ γ last k Q q a bb rest tt o' o)
include h
theorem IfAt.sets' : ∀ x ∈ sets1 (.ifS q a bb), x ∈ S := fun x hx => h.hsets x (by rw [Tree.sets]; exact List.mem_append_left _ hx)
theorem IfAt.setsR : ∀ x ∈ Tree.sets rest, x ∈ S := fun x hx => h.hsets x (by rw [Tree.sets]; exact List.mem_append_right _ hx)
theorem IfAt.scope (hG : GoOk W K M f go) {bm} (hm : go (c.past (.ifS q a bb)) last later rest k = some bm) (hf : Free (names γ) (usesB · bm)) :
    Ends W M f (sets1 (.ifS q a bb)) c ρ σ c (last.no !rest.isEmpty) (if tt then a else bb) done (Branch M bm Q σ) o' :=
  scope_ends hG h.at' h.hlast h.hsets h.hnorm hm hf (fun _ => if_gives) .refl rfl h.seq h.ends (fun _ h => h) fun σ1 => ⟨_, .inr rfl, fun h => h, fun _ h => h⟩
theorem IfAt.alone (hl : leaves a = true) (ht : tt = true) (q1 : ∀ v, Q (.ret v) → Qi (.ret v)) (q2 : ∀ σ1, Q (.cont (Model.pop σ σ1)) → Qi (.cont σ1)) {ci bd} :
    Ends W M f (sets1 (.ifS q a bb)) c ρ σ ci .more bd done Qi o' :=
  leave_ends h.at' h.sets' h.seq (fun _ => no_next h.body (by rw [ht]; exact hl)) h.ends q1 q2
/-- The rest, where nothing was done. -/
theorem IfAt.others (hb : bb = []) (ht : tt = false) : DSs K ρ rest o ∧ ∀ {c'}, Under c c' → Ends W M f S c0 ρ0 σ0 c' last rest k Q o := by
  have hd := h.body; have hs := h.seq
  subst hb; subst ht; cases hd
  refine ⟨by simpa [Seq, Verification.pop] using hs, fun hu => h.ends.rest hu ?_ ?_⟩ <;> intros <;> simp_all [giving1, giving]
end

theorem ifPlain_normal (hG : GoOk W K M f go) (hk : ∀ c b, k c = some b → Normal b) {alone q a bb} (h : ifPlain r go alone la later' c last later q a bb rest k = some b) : Normal b := by
  simp only [ifPlain, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  · obtain ⟨_, h, rfl⟩ := h; exact normal_after (assuming_normal hG hk h)
  · obtain ⟨_, _, _, h, rfl⟩ := h; exact normal_after (hG.normal hk h)
theorem ifPlain_ok (hr : Good W K M r) (hG : GoOk W K M f go) {q a bb tt} (I : IfAt W K M f go S c0 ρ0 σ0 c ρ σ γ last k Q q a bb rest tt o' o)
    (h : ifPlain r go (leaves a && bb.isEmpty) (last.no !rest.isEmpty) later' c last later q a bb rest k = some b) (hf : Free (names γ) (usesB · b)) : Runs M σ b Q := by
  simp only [ifPlain, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s, hs, a', ha, h⟩ := h
  have hA := I.at'
  have hB : At W (sets1 (.ifS q a bb)) c ρ σ c ρ σ γ := .start hA.ghost
  split at h <;> rename_i al <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  · have all := al
    simp only [Bool.and_eq_true, List.isEmpty_iff] at al
    obtain ⟨b2, h2, rfl⟩ := h
    obtain ⟨f1, f2⟩ := free_after.1 hf
    simp only [uses1, uses] at f1
    obtain ⟨f1, _⟩ := Free.or.1 f1; obtain ⟨f1, f3⟩ := Free.or.1 f1
    refine after_run (assuming_normal hG I.hnorm h2) rfl (if_runs (bool_ev hA.state.ok hA.ghost hr hs f1 I.test) (fun ht => ?_) fun ht => ?_)
    · refine assuming_ok hr hG hB (fun _ => rfl) if_sets.1 done_normal (fun p hp => ?_) ha f3 (by have := I.body; rwa [ht] at this) ?_
      · simp only [List.mem_singleton] at hp; subst hp; exact ht ▸ I.test
      · rw [all]; exact I.alone (Qi := Branch M b2 Q σ) al.1 ht (fun _ h => h) fun _ h => h
    · obtain ⟨hd, E⟩ := I.others al.2 ht
      refine go_unit (assuming_ok hr hG hA I.hlast I.setsR I.hnorm (fun p hp => ?_) h2 f2 hd (E .refl))
      simp only [List.mem_singleton] at hp; subst hp; exact ht ▸ I.test
  · obtain ⟨b', hb, bm, hm, rfl⟩ := h
    obtain ⟨f1, f2⟩ := free_after.1 hf
    simp only [uses1, uses, uses_else] at f1
    obtain ⟨f1, f4⟩ := Free.or.1 f1; obtain ⟨f1, f3⟩ := Free.or.1 f1
    rw [show (leaves a && bb.isEmpty) = false by simpa using al] at ha
    have E := I.scope hG hm f2
    have hd := I.body
    refine after_run (hG.normal I.hnorm hm) rfl (if_runs (bool_ev hA.state.ok hA.ghost hr hs f1 I.test) (fun ht => ?_) fun ht => else_runs ?_) <;> subst ht
    · exact assuming_ok hr hG hB (fun _ => rfl) if_sets.1 done_normal (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact I.test) ha f3 hd E
    · exact assuming_ok hr hG hB (fun _ => rfl) if_sets.2 done_normal (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact I.test) hb f4 hd E

/-- The value whose constructor a test tells. -/
theorem tested (hr : Good W K M r) (hA : At W S c0 ρ0 σ0 c ρ σ γ) {q e n yes tt x} (hq : DEv K ρ q (.bool tt)) (h : c.test (norm c q) = some (e, n, yes))
    (hx : on r c e = some x) : ∃ w v t, DEv K ρ e w ∧ ty c e = some t ∧ Same W t w v ∧ (Free (names γ) (uses · x) → Evals M σ x v) ∧
      ∀ d, W.data t = some d → tagged d ∧ (Is d n w ↔ tt = yes) := by
  obtain ⟨w, hw, ht⟩ := test_ok hA.state (norm_means (c := c) hq) h
  simp only [on, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
  obtain ⟨t, hty, hx⟩ := hx
  obtain ⟨v, hv, sv⟩ := hr _ _ _ _ _ _ hA.state hx _ hw
  exact ⟨w, v, t, hw, hty, sv, fun hf => evals_there hf ghost_rel hv, fun d hd => ht t d v hty hd sv⟩
theorem name_data (hs : State W c ρ σ) {e n body p} (h : naming c e n body = some p) (ht : ty c e = some t) : ∃ d, W.data t = some d := by
  simp only [naming, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ns, d, c1⟩, hn, _⟩ := h
  obtain ⟨t', _, _, _, ht', hd, _⟩ := name_eq hs hn
  rw [ht] at ht'; cases ht'; exact ⟨_, hd⟩

theorem ifYes_normal (hG : GoOk W K M f go) (hk : ∀ c b, k c = some b → Normal b) {alone q a bb e n} (h : ifYes r go e n alone la later' c last later q a bb rest k = some b) : Normal b := by
  simp only [ifYes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  · obtain ⟨_, _, _, h, rfl⟩ := h; exact normal_after (assuming_normal hG hk h)
  · obtain ⟨_, _, _, _, _, h, rfl⟩ := h; exact normal_after (hG.normal hk h)
theorem ifYes_ok (hr : Good W K M r) (hG : GoOk W K M f go) {q a bb tt e n} (I : IfAt W K M f go S c0 ρ0 σ0 c ρ σ γ last k Q q a bb rest tt o' o)
    (ht : c.test (norm c q) = some (e, n, true))
    (h : ifYes r go e n (leaves a && bb.isEmpty) (last.no !rest.isEmpty) later' c last later q a bb rest k = some b) (hf : Free (names γ) (usesB · b)) : Runs M σ b Q := by
  simp only [ifYes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, ⟨a', p, nm⟩, ha, h⟩ := h
  have hA := I.at'
  have hB : At W (sets1 (.ifS q a bb)) c ρ σ c ρ σ γ := .start hA.ghost
  obtain ⟨w, v, t, hw, hty, sv, hv, hd⟩ := tested hr hA I.test ht hx
  obtain ⟨d, hdt⟩ := name_data hA.state ha hty
  obtain ⟨tg, hi⟩ := hd d hdt
  obtain ⟨n1, n2⟩ := naming_ok hB ha hw hty hdt sv tg
  split at h <;> rename_i al <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  · have all := al
    simp only [Bool.and_eq_true, List.isEmpty_iff] at al
    obtain ⟨s, hs, b2, h2, rfl⟩ := h
    obtain ⟨f1, f2⟩ := free_after.1 hf
    obtain ⟨s, rfl, hl⟩ := test_like hs
    refine after_run (assuming_normal hG I.hnorm h2) hl (testOf_ok hs (D := names γ) (by simpa only [uses1] using f1) hv (fun _ hq hf => bool_ev hA.state.ok hA.ghost hr hq hf I.test)
      (fun hu => n1 fun h => by rw [hi.1 h] at hu; cases hu) (fun hu fa => ?_) fun hu _ => ?_)
    · obtain ⟨new, γ', c1, p1, p2, p3, p4, p5, p6, p7, _⟩ := n2 (hi.2 hu)
      refine ⟨new, p1, p2, hG.does p4 (fun _ => rfl) if_sets.1 done_normal p3 (p5 fa) (by have := I.body; rwa [hu] at this) ?_⟩
      rw [all]; exact I.alone (Qi := Branch M b2 Q σ) al.1 hu (fun _ h => h) fun _ h => h
    · obtain ⟨hd, E⟩ := I.others al.2 hu
      refine go_unit (assuming_ok hr hG hA I.hlast I.setsR I.hnorm (fun p hp => ?_) h2 f2 hd (E .refl))
      simp only [List.mem_singleton] at hp; subst hp; exact hu ▸ I.test
  · obtain ⟨b', hb, s, hs, bm, hm, rfl⟩ := h
    obtain ⟨f1, f2⟩ := free_after.1 hf
    obtain ⟨s, rfl, hl⟩ := test_like hs
    rw [show (leaves a && bb.isEmpty) = false by simpa using al] at ha n2
    have E := I.scope hG hm f2
    have hd := I.body
    refine after_run (hG.normal I.hnorm hm) hl (testOf_ok hs (D := names γ) (by simpa only [uses1] using f1) hv (fun _ hq hf => bool_ev hA.state.ok hA.ghost hr hq hf I.test)
      (fun hu => n1 fun h => by rw [hi.1 h] at hu; cases hu) (fun hu fa => ?_) fun hu fb => else_runs ?_)
    · obtain ⟨new, γ', c1, p1, p2, p3, p4, p5, p6, p7, _⟩ := n2 (hi.2 hu)
      subst hu
      exact ⟨new, p1, p2, hG.does p4 (fun _ => rfl) if_sets.1 done_normal p3 (p5 fa) hd (E.more p6 p7)⟩
    · subst hu
      exact assuming_ok hr hG hB (fun _ => rfl) if_sets.2 done_normal (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact I.test) hb (by simpa only [uses_else] using fb) hd E

theorem ifNo_normal (hG : GoOk W K M f go) (hk : ∀ c b, k c = some b → Normal b) {alone q a bb e n} (h : ifNo r go e n alone la later' c last later q a bb rest k = some b) : Normal b := by
  simp only [ifNo, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  · obtain ⟨⟨_, _, _⟩, h, _, _, rfl⟩ := h; exact normal_after (naming_normal (fun _ _ h => hG.normal hk h) h)
  · obtain ⟨_, _, _, _, _, h, rfl⟩ := h; exact normal_after (hG.normal hk h)
theorem ifNo_ok (hr : Good W K M r) (hG : GoOk W K M f go) {q a bb tt e n} (I : IfAt W K M f go S c0 ρ0 σ0 c ρ σ γ last k Q q a bb rest tt o' o)
    (ht : c.test (norm c q) = some (e, n, false))
    (h : ifNo r go e n (leaves a && bb.isEmpty) (last.no !rest.isEmpty) later' c last later q a bb rest k = some b) (hf : Free (names γ) (usesB · b)) : Runs M σ b Q := by
  simp only [ifNo, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, a', ha, h⟩ := h
  have hA := I.at'
  have hB : At W (sets1 (.ifS q a bb)) c ρ σ c ρ σ γ := .start hA.ghost
  obtain ⟨w, v, t, hw, hty, sv, hv, hd⟩ := tested hr hA I.test ht hx
  split at h <;> rename_i al <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  · simp only [al, ite_true] at ha
    simp only [Bool.and_eq_true, List.isEmpty_iff] at al
    obtain ⟨⟨b', p, nm⟩, hb, q', hq', rfl⟩ := h
    obtain ⟨d, hdt⟩ := name_data hA.state hb hty
    obtain ⟨tg, hi⟩ := hd d hdt
    obtain ⟨n1, n2⟩ := naming_ok hA hb hw hty hdt sv tg
    have hn' := naming_normal (fun _ _ h => hG.normal I.hnorm h) hb
    obtain ⟨f1, f2⟩ := free_after.1 hf
    -- what `a` does, which leaves
    have leave : ∀ {Qi : Ctl → Prop}, tt = true → Free (names γ) (usesB · a') → (∀ v, Q (.ret v) → Qi (.ret v)) → (∀ σ1, Q (.cont (Model.pop σ σ1)) → Qi (.cont σ1)) → Runs M σ a' Qi := by
      intro Qi hu fa q1 q2
      refine assuming_ok hr hG hB (fun _ => rfl) if_sets.1 done_normal (fun p hp => ?_) ha fa (by have := I.body; rwa [hu] at this) (I.alone al.1 hu q1 q2)
      simp only [List.mem_singleton] at hp; subst hp; exact hu ▸ I.test
    have after' : tt = false → ∃ new, Pat.run v p = some (some new) ∧ (nm = false → new = []) ∧ Runs M (new ++ σ) b' Q := by
      intro hu
      obtain ⟨new, γ', c1, p1, p2, p3, p4, p5, p6, p7, _⟩ := n2 (hi.2 hu)
      obtain ⟨hd, E⟩ := I.others al.2 hu
      exact ⟨new, p1, p2, hG.does p4 I.hlast I.setsR I.hnorm p3 (p5 f2) hd (E p6)⟩
    split at f1 <;> rename_i hnm
    · rw [ite_eq_left hnm]
      simp only [uses1] at f1
      obtain ⟨f1, f3⟩ := Free.or.1 f1
      cases hu : tt with
      | true => exact after_leaves hn' (hv f1) (n1 fun h => by rw [hi.1 h] at hu; cases hu) (leave hu f3 (fun _ h => ⟨nofun, h⟩) fun _ h => ⟨nofun, h⟩)
      | false => obtain ⟨new, p1, _, p2⟩ := after' hu; exact after_else hn' (hv f1) p1 p2
    · rw [ite_eq_right hnm]
      simp only [uses1, uses] at f1
      obtain ⟨f1, _⟩ := Free.or.1 f1; obtain ⟨f1, f3⟩ := Free.or.1 f1
      refine after_run hn' rfl (if_runs (bool_ev hA.state.ok hA.ghost hr hq' f1 I.test) (fun hu => ?_) fun hu => ?_)
      · exact leave hu f3 (fun _ h => h) fun _ h => h
      · obtain ⟨new, _, p1, p2⟩ := after' hu
        rw [p1 (by simpa using hnm)] at p2; exact go_unit p2
  · obtain ⟨⟨b', p, nm⟩, hb, s, hs, bm, hm, rfl⟩ := h
    obtain ⟨d, hdt⟩ := name_data hA.state hb hty
    obtain ⟨tg, hi⟩ := hd d hdt
    obtain ⟨n1, n2⟩ := naming_ok hB hb hw hty hdt sv tg
    obtain ⟨f1, f2⟩ := free_after.1 hf
    obtain ⟨s, rfl, hl⟩ := test_like hs
    rw [show (leaves a && bb.isEmpty) = false by simpa using al] at ha
    have E := I.scope hG hm f2
    have hd := I.body
    refine after_run (hG.normal I.hnorm hm) hl (testOf_ok (u := !tt) hs (D := names γ) (by simpa only [uses1] using f1) hv (fun _ hq hf => bool_ev hA.state.ok hA.ghost hr hq hf (.not I.test))
      (fun hu => n1 fun h => by rw [hi.1 h] at hu; cases hu) (fun hu fb => ?_) fun hu fa => else_runs ?_)
    · have hu : tt = false := by simpa using hu
      obtain ⟨new, γ', c1, p1, p2, p3, p4, p5, p6, p7, _⟩ := n2 (hi.2 hu)
      subst hu
      exact ⟨new, p1, p2, hG.does p4 (fun _ => rfl) if_sets.2 done_normal p3 (p5 fb) hd (E.more p6 p7)⟩
    · have hu : tt = true := by simpa using hu
      subst hu
      exact assuming_ok hr hG hB (fun _ => rfl) if_sets.1 done_normal (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact I.test) ha (by simpa only [uses_else] using fa) hd E

theorem stIf_normal (hG : GoOk W K M f go) (hk : ∀ c b, k c = some b → Normal b) {q a bb} (h : stIf f r go c last later q a bb rest k = some b) : Normal b := by
  unfold stIf at h; dsimp only at h; split at h
  · exact ifYes_normal hG hk h
  · exact ifNo_normal hG hk h
  · exact ifPlain_normal hG hk h
theorem stIf_ok (hr : Good W K M r) (hG : GoOk W K M f go) {q a bb tt} (I : IfAt W K M f go S c0 ρ0 σ0 c ρ σ γ last k Q q a bb rest tt o' o)
    (h : stIf f r go c last later q a bb rest k = some b) (hf : Free (names γ) (usesB · b)) : Runs M σ b Q := by
  unfold stIf at h; dsimp only at h; split at h
  · exact ifYes_ok hr hG I ‹_› h hf
  · exact ifNo_ok hr hG I ‹_› h hf
  · exact ifPlain_ok hr hG I h hf

/-! ## A block -/

/-- Its declarations stay where the rest is run. -/
theorem stBlock_ok (hG : GoOk W K M f go) (hA : At W S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more → k = done) {bd} (hS : ∀ x ∈ sets (.block bd :: rest), x ∈ S)
    (hkn : ∀ c b, k c = some b → Normal b) {a bm} (ha : go c (last.no !rest.isEmpty) later' bd done = some a) (hm : go (c.past (.block bd)) last later rest k = some bm)
    (hf : Free (names γ) (usesB · (andThen a bm))) (hd : DSs K ρ bd o') (hs : Seq K ρ rest (Verification.pop ρ) o o') (E : Ends W M f S c0 ρ0 σ0 c last (.block bd :: rest) k Q o) :
    Runs M σ (andThen a bm) Q := by
  obtain ⟨f1, f2⟩ := free_then.1 hf
  refine then_runs (hG.normal hkn hm) (hG.does (.start hA.ghost) (fun _ => rfl) (S := sets1 (.block bd)) (fun x hx => by simpa only [sets1] using hx) done_normal ha f1 hd ?_)
  exact scope_ends hG hA hk hS hkn hm f2 (fun z h => by simpa only [giving1] using h) .refl rfl hs E (fun _ h => h) fun σ1 => ⟨σ1, .inl rfl, fun h => h, fun _ h => h⟩

/-! ## A variable that a statement gives its value -/

omit [JHost] in
theorem after_letE {y x b} (hb : Normal b) (h : RunsE M σ x fun | .val v σ1 => Runs M ((y, v) :: σ1) b Q | r => Q r) : Runs M σ (after (.letS y [] (some x)) b) Q := by
  obtain ⟨r, hr, hq⟩ := h; obtain ⟨n, hn⟩ := fuel hr
  cases r with
  | val v σ1 =>
    refine then_runs hb (runs_one (r := .val .unit ((y, v) :: σ1)) ⟨n + 2, ?_⟩ nofun (go_unit hq))
    simp only [Model.stmts]; rw [eval_more (Nat.le_succ n) _ hn]; cases v <;> simp [next, typed]
  | ret v => exact then_runs hb (runs_one (r := .ret v) ⟨n + 1, by simp only [Model.stmts]; rw [hn]; rfl⟩ nofun hq)
  | cont σ1 => exact then_runs hb (runs_one (r := .cont σ1) ⟨n + 1, by simp only [Model.stmts]; rw [hn]; rfl⟩ nofun hq)
omit [JHost] in
theorem asValue_runs {b} (h : Runs M σ b fun r => Q (r.leave σ)) : RunsE M σ (asValue b) Q := by
  unfold asValue; split
  · rename_i e
    obtain ⟨r, hr, hq⟩ := h; obtain ⟨n, hn⟩ := fuel hr
    cases n with
    | zero => simp [runB, Model.stmts] at hn
    | succ n =>
      simp only [runB, Model.stmts] at hn
      have := leave_same (hn ▸ (Model.frame n).eval M σ e)
      rw [this] at hq
      exact ⟨r, gives_eval ⟨n, hn⟩, hq⟩
  · exact blockE_runs h
/-- What a statement that declares nothing leaves has the variables that were there. -/
theorem single_pop {s : JS} (hs : ∀ y t e, s ≠ .const y t e ∧ s ≠ .decl y t) (h : DSs K ρ [s] o') {ρ'} (he : o' = .next ρ' ∨ o' = .cont ρ') : Verification.pop ρ ρ' = ρ' := by
  have pp : ∀ ρ', Verification.pop ρ (Verification.pop ρ ρ') = Verification.pop ρ ρ' := fun ρ' => by
    simp only [Verification.pop, List.drop_drop, List.length_drop]; congr 1; omega
  cases h with
  | const => exact absurd rfl (hs _ _ _).1
  | decl => exact absurd rfl (hs _ _ .null).2
  | @set _ y e w _ _ h1 h2 =>
    cases h2
    rcases he with h | h <;> cases h
    have : (ρ.set y w).length = ρ.length := by have := congrArg List.length (jset_names (ρ := ρ) (x := y) (w := w)); simpa using this
    simp [Verification.pop, this]
  | ret | subRet => rcases he with h | h <;> cases h
  | cont => rcases he with h | h <;> cases h; simp [Verification.pop]
  | subCont => rcases he with h | h <;> cases h; exact pp _
  | subNext h1 h2 h3 => cases h3; rcases he with h | h <;> cases h; exact pp _
/-- Statements, as the first ones and then the others. -/
theorem split_ok : ∀ {a b : List JS} {ρ}, DSs K ρ (a ++ b) o → ∃ o', DSs K ρ a o' ∧ Seq K ρ b id o o'
  | [], _, ρ, h => ⟨.next ρ, .nil, h⟩
  | s :: a, b, ρ, h => by
    cases h with
    | const h1 h2 => obtain ⟨o', h3, h4⟩ := split_ok h2; exact ⟨o', .const h1 h3, by cases o' <;> exact h4⟩
    | decl h2 => obtain ⟨o', h3, h4⟩ := split_ok h2; exact ⟨o', .decl h3, by cases o' <;> exact h4⟩
    | set h1 h2 => obtain ⟨o', h3, h4⟩ := split_ok h2; exact ⟨o', .set h1 h3, by cases o' <;> exact h4⟩
    | ret h => exact ⟨.ret _, .ret h, rfl⟩
    | cont => exact ⟨.cont _, .cont, rfl⟩
    | subRet h1 h2 => exact ⟨.ret _, .subRet h1 h2, rfl⟩
    | subCont h1 h2 => exact ⟨.cont _, .subCont h1 h2, rfl⟩
    | subNext h1 h2 h3 => obtain ⟨o', h4, h5⟩ := split_ok h3; exact ⟨o', .subNext h1 h2 h4, by cases o' <;> exact h5⟩

omit [JHost] in
theorem look_giving {cs : List (String × List JS)} {s b} (h : cs.lookup s = some b) (hl : givingC x cs = true) : giving x b = true := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    obtain ⟨n, c⟩ := c
    simp only [givingC, Bool.and_eq_true] at hl
    simp only [List.lookup] at h; split at h
    · cases h; exact hl.1
    · exact ih h hl.2
theorem dsel_giving {s b} (h : DSel K ρ s b) (hl : giving1 x s = true) : giving x b = true := by
  cases h with
  | block => simpa only [giving1] using hl
  | @ifS _ _ t => exact if_gives hl
  | @switch _ _ s cs d =>
    simp only [giving1, Bool.and_eq_true] at hl
    cases hc : cs.lookup s with
    | none => exact hl.2
    | some b => exact look_giving hc hl.1
omit [JHost] in
theorem look_sets {cs : List (String × List JS)} {s b} (h : cs.lookup s = some b) : ∀ x ∈ sets b, x ∈ setsC cs := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    obtain ⟨n, c⟩ := c
    intro x hx
    simp only [setsC, List.mem_append]
    simp only [List.lookup] at h; split at h
    · cases h; exact .inl hx
    · exact .inr (ih h x hx)
theorem dsel_sets {s b} (h : DSel K ρ s b) : ∀ x ∈ sets b, x ∈ sets1 s := by
  cases h with
  | block => simp only [sets1]; exact fun _ h => h
  | @ifS _ _ t => cases t; exact if_sets.2; exact if_sets.1
  | @switch _ _ s cs d =>
    intro x hx
    simp only [sets1, List.mem_append]
    cases hc : cs.lookup s with
    | none => rw [hc] at hx; exact .inr hx
    | some b => rw [hc] at hx; exact .inl (look_sets hc x hx)
omit [JHost] in
theorem giving_tail {s : JS} (h : giving x (s :: ss) = true) : ss = [] ∧ giving1 x s = true ∨ giving x ss = true := by
  cases ss with
  | nil => exact .inl ⟨rfl, by simpa only [giving] using h⟩
  | cons => rw [giving] at h; · exact .inr (Bool.and_eq_true _ _ ▸ h).2
            · nofun
/-- One variable at most is given its value at the end. -/
theorem gives_one {ρ ss o} : DSs K ρ ss o → ∀ {ρ'}, o = .next ρ' → giving x ss = true → giving y ss = true → x = y
  | .nil, _, _, h, _ => by simp [giving] at h
  | .const _ hs, _, e, h, h' | .decl hs, _, e, h, h' => by
    rcases giving_tail h with ⟨_, h⟩ | h; · simp [giving1] at h
    rcases giving_tail h' with ⟨_, h'⟩ | h'; · simp [giving1] at h'
    exact gives_one hs e h h'
  | .set _ hs, _, e, h, h' => by
    rcases giving_tail h with ⟨rfl, h⟩ | h <;> rcases giving_tail h' with ⟨h0, h'⟩ | h'
    · simp only [giving, giving1, beq_iff_eq] at h h'; rw [h, h']
    · simp [giving] at h'
    · subst h0; simp [giving] at h
    · exact gives_one hs e h h'
  | .ret _, _, e, _, _ | .cont, _, e, _, _ | .subRet _ _, _, e, _, _ | .subCont _ _, _, e, _, _ => by cases e
  | .subNext sel hb hs, _, e, h, h' => by
    rcases giving_tail h with ⟨rfl, h⟩ | h <;> rcases giving_tail h' with ⟨h0, h'⟩ | h'
    · exact gives_one hb rfl (dsel_giving sel h) (dsel_giving sel h')
    · simp [giving] at h'
    · subst h0; simp [giving] at h
    · exact gives_one hs e h h'

theorem stGives_normal (hG : GoOk W K M f go) (hk : ∀ c b, k c = some b → Normal b) {s : JS} (h : stGives f go c last later x t s rest k = some b) : Normal b := by
  simp only [stGives, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, _, h, rfl⟩ := h; exact normal_after (hG.normal hk h)
omit [JHost] in
/-- Where `x`, which will be named `y`, doesn't have its value yet. -/
theorem At.pending (hA : At W S c0 ρ0 σ0 c ρ σ γ) (hx : c.vars.lookup x = none) :
    At W S c0 ρ0 σ0 { (c.declare x t).1 with vars := c.vars, unset := x :: (c.declare x t).1.unset } ρ σ γ := by
  have hs := hA.state
  have un : ∀ z, (x :: (c.declare x t).1.unset).contains z = true ↔ z = x ∨ c.unset.contains z = true := fun z => by
    by_cases h : z = x <;> simp [Cx.declare, Cx.forget, h]
  refine ⟨⟨?_, fun y hy => ?_⟩, hA.since, hA.under.trans ?_, hA.used⟩
  · refine { hs with reserved := ?_, used := ?_, only := ?_, vars := ?_, facts := ?_, named := ?_, still := ?_, nots := ?_ }
    · exact fun y hy => ⟨.tail _ (hs.reserved y hy).1, (hs.reserved y hy).2⟩
    · exact fun a b d h => .tail _ (hs.used a b d h)
    · intro z hz
      have := hs.only z hz
      unfold Cx.has at this ⊢
      rcases Bool.or_eq_true_iff.1 this with h | h
      · exact Bool.or_eq_true_iff.2 (.inl h)
      · exact Bool.or_eq_true_iff.2 (.inr ((un z).2 (.inr h)))
    · intro a b d w h h'
      refine hs.vars a b d w h ?_
      rw [Bool.eq_false_iff] at h' ⊢; exact fun h => h' ((un a).2 (.inr h))
    · exact fun p t k ns h => hs.facts p t k ns (List.mem_filter.1 h).1
    · exact fun p t k ns h => hs.named p t k ns (List.mem_filter.1 h).1
    · intro p t k ns h f y hy
      have := hs.still p t k ns (List.mem_filter.1 h).1 f y hy; exact ⟨.tail _ this.1, this.2⟩
    · exact fun p t k h => hs.nots p t k (List.mem_filter.1 h).1
  · have := hA.ghost.clear y hy; exact ⟨.tail _ this.1, this.2⟩
  · refine ⟨fun _ _ h => h, fun _ h => .tail _ h, fun z hz h => ?_, fun _ _ _ h h' => by rw [show c.vars.lookup _ = _ from h] at h'; cases h'⟩
    rcases (un z).1 h with rfl | h
    · rw [hx] at hz; cases hz
    · exact h
/-- `ρb`: the variables that the rest has. -/
theorem stGives_ok {ρb : JEnv} (hG : GoOk W K M f go) (hA : At W S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more → k = done) {s : JS} (hS : ∀ x ∈ sets (s :: rest), x ∈ S)
    (hkn : ∀ c b, k c = some b → Normal b) (h : stGives f go c last later x t s rest k = some b) (hf : Free (names γ) (usesB · b))
    (hx : c.vars.lookup x = none) (hlx : last.gave x = none) (hS' : x ∈ ρ0.map (·.1) → x ∈ S) (hs : giving1 x s = true) (d1 : DSs K ρ [s] o') (d2 : Seq K ρ rest (Verification.pop ρb) o o')
    (hb : ∃ E, ρ.map (·.1) = E ++ ρb.map (·.1)) (hb0 : ∃ E, ρb.map (·.1) = E ++ ρ0.map (·.1))
    (E : Ends W M f S c0 ρ0 σ0 c last (s :: rest) k Q o) : Runs M σ b Q := by
  have hS1 : ∀ x ∈ sets1 s, x ∈ S := fun x hx => hS x (by rw [sets]; exact List.mem_append_left _ hx)
  have hS2 : ∀ x ∈ sets rest, x ∈ S := fun x hx => hS x (by rw [sets]; exact List.mem_append_right _ hx)
  simp only [stGives, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨b1, h1, bm, hm, rfl⟩ := h
  obtain ⟨f1, f2⟩ := free_after.1 hf
  simp only [uses1, usesO, uses_value] at f1
  have d3 := fun ρ' => single_pop (ρ' := ρ') (fun y t e => by constructor <;> rintro rfl <;> simp [giving1] at hs) d1
  refine after_letE (hG.normal hkn hm) (asValue_runs (hG.does ((At.start (S := sets1 s) hA.ghost).pending hx) (fun _ => rfl) (fun x hx => by simpa [sets] using hx) done_normal h1 f1 d1 ?_))
  have ext' : ∀ {ρ' σ1}, Since W (sets1 s) c ρ σ ρ' σ1 → ∃ E, ρ'.map (·.1) = E ++ ρb.map (·.1) := fun h => by
    obtain ⟨E1, h1⟩ := h.ext; obtain ⟨E2, h2⟩ := hb; exact ⟨E1 ++ E2, by rw [h1, h2, List.append_assoc]⟩
  cases o' with
  | ret w => cases d2; exact fun v hv => ⟨(E v hv).1, nofun⟩
  | cont ρ' =>
    cases d2; intro σ1 h
    have := hA.since.scope hA.under hA.used hS1 h (.inr rfl)
    rw [d3 ρ' (.inr rfl)] at this
    exact ⟨(E _ (this.drop (ext' h) hb0)).1, nofun⟩
  | next ρ' =>
    refine ⟨fun c1 b1 σ1 γ1 _ _ _ he => ?_, fun x' t' v w σ1 hl hx' sv h _ => ?_⟩
    · have := he.still x t rfl; rw [giving, hs] at this; cases this
    · cases hl
      have hv0 : ∀ z y t w, c.vars.lookup z = some (y, t) → giving1 z s = true → ρ'.lookup z = some w → ∃ v, σ1.lookup y = some v ∧ Same W t w v := by
        intro z y t' w' a b _
        have := gives_one d1 rfl (x := z) (y := x) (by simpa only [giving] using b) (by simpa only [giving] using hs)
        subst this; rw [hx] at a; cases a
      have g := ghost_past hA.ghost h (fun _ h => h) hv0 (.inr rfl)
      rw [d3 ρ' (.inl rfl)] at g
      have sn := hA.since.scope hA.under hA.used hS1 h (.inr rfl)
      rw [d3 ρ' (.inl rfl)] at sn
      have g : Ghost W (c.past s) (Verification.pop ρb ρ') (Model.pop σ σ1) γ := ⟨g.state.drop (ext' h), g.clear⟩
      have sn := sn.drop (ext' h) hb0
      have hon := (jpop (ext' h) h.once).2.1
      have hx' : ∀ u, (Verification.pop ρb ρ').lookup x = some u → u = w := fun u hu => hx' u (pop_sub (ext' h) h.once hu)
      have hP : At W S c0 ρ0 σ0 (c.past s) (Verification.pop ρb ρ') (Model.pop σ σ1) γ := ⟨g, sn, hA.under.trans past_under, hA.used⟩
      have hD := hP.declare (x := x) (t := t) (v := v) (U := ((c.past s).declare x t).1.unset) hx hS' (fun _ _ => rfl) hon ⟨[], rfl⟩ (fun z hz => by simp [Cx.declare, Cx.forget, hz])
        fun _ u hu => hx' u hu ▸ sv
      have hu : Under c ((c.past s).declare x t).1 := (past_under (s := s)).trans ((At.start (S := [x]) g).declare (x := x) (t := t) (v := v) (U := ((c.past s).declare x t).1.unset) hx
        (fun _ => .head _) (fun _ _ => rfl) hon ⟨[], rfl⟩ (fun z hz => by simp [Cx.declare, Cx.forget, hz]) fun _ u hu => hx' u hu ▸ sv).under
      refine hG.does hD hk hS2 hkn hm f2 d2 (E.rest hu ?_ ?_)
      · intro _ z hz hv
        have := gives_one d1 rfl (x := z) (y := x) (by simpa only [giving] using hz) (by simpa only [giving] using hs)
        subst this; rw [hx] at hv; cases hv
      · rintro rfl z t' rfl
        rw [Bool.eq_false_iff]; intro hz
        have := gives_one d1 rfl (x := z) (y := x) (by simpa only [giving] using hz) (by simpa only [giving] using hs)
        subst this; simp [Tail.gave] at hlx
end Leanto.Backend.Rust.Tree
