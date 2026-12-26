import Leanto.Backend.TypeScript.SwitchProof
import Leanto.Backend.TypeScript.TSStmts
import Leanto.Backend.Flow.BodyFn
import Leanto.Backend.Flow.BodyBranch
/-!
# How TypeScript puts code together, as the general proof of statements has it

`tsSide`: TypeScript's code (TSStmts.lean) does what Flow/Body.lean asks, and its values are those of the proved tree.
-/
namespace Leanto.Backend.TypeScript
open Leanto.Core Leanto.Verification Correctness.Runtime
open Flow.Body (Ctl Left Then)
open Leanto.Backend.Tree (Is key_look look key)
open Tree (Cx.data)
attribute [local instance] jsLang

variable {M : Module} {σ τ : Env} {a b : List S} {e : End} {P Q : Ctl Val → Prop}

/-! ## Statements among others -/

theorem Does.nil : Does M σ [] (.next σ) := fun _ _ h => by cases h with | next h => exact h
/-- `b`, after something that leaves the variables `τ`. -/
theorem Does.step (h : ∀ {ss r}, Runs M τ ss r → Runs M σ (a ++ ss) r) (hb : Does M τ b e) : Does M σ (a ++ b) e := fun k r ha => by
  rw [List.append_assoc]; exact h (hb k r ha)
theorem Does.stop (h : Does M σ a e) (he : e.goes = false) : Does M σ (a ++ b) e := fun k r ha => by
  rw [List.append_assoc]; exact h _ r (ha.skip he)
theorem Does.app (h : Does M σ a (.next τ)) (hb : Does M τ b e) : Does M σ (a ++ b) e := hb.step fun hr => h _ _ (.next hr)

/-- What `Q` says of how code ends, said of an end in TypeScript. -/
def End.is (Q : Ctl Val → Prop) : End → Prop
  | .ret v => Q (.ret v) | .next σ => Q (.val .far σ) | .cont σ => Q (.cont σ) | .brk _ => False
theorem End.is.mono (hq : ∀ r, P r → Q r) : ∀ {e : End}, e.is P → e.is Q
  | .ret _, h | .next _, h | .cont _, h => hq _ h
theorem End.is.brk : ∀ {e : End}, e.is Q → e.isBrk = false
  | .ret _, _ | .next _, _ | .cont _, _ => rfl
/-- Its variables are gone, or not. -/
theorem End.is.here : ∀ {e : End}, e.is (Flow.Body.After σ P) → e.is P
  | .ret _, h => h
  | .next _, h | .cont _, h => h _ .refl
theorem End.is.pop : ∀ {e : End}, e.is (Flow.Body.After σ P) → (e.pop σ).is P
  | .ret _, h => h
  | .next _, h | .cont _, h => h _ Left.pop
/-- `b` ends, with what `Q` says. -/
def BRuns (M : Module) (σ : Env) (b : List S) (Q : Ctl Val → Prop) : Prop := ∃ e, Does M σ b e ∧ e.is Q
theorem BRuns.mono (hq : ∀ r, P r → Q r) (h : BRuns M σ b P) : BRuns M σ b Q := h.imp fun _ h => ⟨h.1, h.2.mono hq⟩
theorem BRuns.nil (h : Q (.val .far σ)) : BRuns M σ [] Q := ⟨_, .nil, h⟩
theorem BRuns.step (h : ∀ {ss r}, Runs M τ ss r → Runs M σ (a ++ ss) r) (hb : BRuns M τ b Q) : BRuns M σ (a ++ b) Q := hb.imp fun _ hb => ⟨hb.1.step h, hb.2⟩
theorem BRuns.app (h : BRuns M σ a (Then (b = []) .far (BRuns M · b Q) Q)) : BRuns M σ (a ++ b) Q := by
  obtain ⟨e, h, q⟩ := h
  cases e with
  | ret | cont => exact ⟨_, h.stop rfl, q⟩
  | brk => exact q.elim
  | next σ1 =>
    rcases q with ⟨rfl, q⟩ | ⟨_, e, h', q⟩
    · exact ⟨.next σ1, by rwa [List.append_nil], q⟩
    · exact ⟨e, h.app h', q⟩
theorem BRuns.braces (h : BRuns M σ a (Flow.Body.After σ P)) : BRuns M σ (inBraces a) P := by
  obtain ⟨e, h, q⟩ := h
  unfold inBraces; split
  · exact ⟨_, h.block, q.pop⟩
  · exact ⟨_, h, q.here⟩
/-- What doesn't come to its end. -/
theorem BRuns.leaves (h : BRuns M σ a fun r => (∀ v σ1, r ≠ .val v σ1) ∧ P r) : BRuns M σ (a ++ b) P := by
  obtain ⟨e, h, q⟩ := h
  cases e with
  | ret | cont => exact ⟨_, h.stop rfl, q.2⟩
  | brk => exact q.elim
  | next => exact absurd rfl (q.1 _ _)

theorem set_eq {y : String} {v : Val} : ∀ {σ : Env}, Flow.Body.set σ y v = Env.set σ y v
  | [] => rfl
  | (z, w) :: σ => by unfold Flow.Body.set Env.set; rw [set_eq]; simp only [eq_comm (a := z)]; split <;> simp_all

/-! ## The language -/

/-- What the proof of statements asks of TypeScript, and its values. `R`: the names that no variable has. -/
def tsSide (R : List String) (M : Module) : Body.Side Val Bool where
  toCode := code
  R := (· ∈ R)
  -- (what no value of the proved tree is)
  unit := .far
  hole := .undef
  Ev σ x P := ∃ v, Evals M σ x.1 v ∧ Evals M σ x.2 v ∧ P v
  Runs := BRuns M
  Normal _ := True
  Free D _ := D = []
  FreeX D _ := D = []
  normal_empty := trivial
  normal_letE _ := trivial
  normal_letN _ := trivial
  normal_assign _ := trivial
  normal_seq _ _ := trivial
  normal_ret := trivial
  normal_cont := trivial
  normal_value := trivial
  normal_letB _ _ := trivial
  free_letE h := ⟨h, h⟩
  free_letN h := h
  free_assign h := ⟨h, h⟩
  free_ret h := h
  free_value h := h
  free_seq h := ⟨h, h⟩
  free_letB h := ⟨h, h⟩
  there {γ σ x P} h := by obtain rfl := List.map_eq_nil_iff.1 h; exact id
  run_mono := .mono
  run_empty := .nil
  run_letE _ _ h hb := by
    obtain ⟨v, _, h, p⟩ := h
    exact (hb v [] p rfl).step (a := [_]) (runs_const h)
  run_letN _ _ h := h.step (a := [_]) runs_decl
  run_assign _ _ h _ hb := by
    obtain ⟨v, _, h, p⟩ := h
    have hb := hb v [] p rfl
    rw [List.nil_append, set_eq] at hb
    exact hb.step (a := [_]) (runs_set h)
  run_ret h hq := by
    obtain ⟨v, h, _, p⟩ := h
    exact ⟨.ret v, fun _ _ ha => by cases ha; exact runs_ret h, hq v p⟩
  run_cont h := ⟨.cont _, fun _ _ ha => by cases ha; exact runs_cont, h⟩
  run_seq _ h := h.braces.app
  run_value h := by cases h
  run_letB h := by cases h
  Same _ := Same
  cx := start R
  Of _ := True
  of _ := id
  Keep l := ∀ y ∈ R, y ∈ l
  keep h k y hy := h y (k y hy)
  Named _ _ _ n w is := ∀ s, w = .str s → decide (s = n) = is
  called _ := []
  named _ := id

variable [JHost] {R : List String} {K : Verification.Calls} {c c' : Ctx} {ρ : JEnv} {γ : Env} {k q : JE} {n s : String} {t : Bool} {r : Rec} {yes no : To}

/-! ## What the code before has found -/

omit [JHost] in
theorem text_data : (tsSide R M).cx.data text = some { kind := .opt, shape := .opt, base := "", args := "", ctors := [] } := rfl
theorem told_ok (hs : Body.State (tsSide R M) c ρ σ) (hk : DEv K ρ k (.str s)) (h : told c k n = some t) : decide (s = n) = t := by
  unfold told at h; split at h
  · cases h
  · rename_i p hp
    replace h := List.exists_of_findSome?_eq_some h
    obtain ⟨⟨q, t', m, is⟩, hf, h⟩ := h
    dsimp only at h
    split at h; · cases h
    split at h; · cases h
    rename_i e e'; simp only [ne_eq, Decidable.not_not] at e e'; subst e e'
    cases is with
    | none => split at h <;> simp at h
    | some is =>
      have := hs.named _ _ _ _ hf _ _ (key_look hk hp).2 text_data s rfl
      split at h
      · rename_i e; subst e; cases h; exact this
      · rename_i e; split at h
        · rename_i e'; cases h; cases e'
          rw [decide_eq_true_eq] at this; subst this; exact decide_eq_false e
        · cases h
/-- `c'` tells more than `c` of what is so in both. -/
abbrev Tells (R : List String) (M : Module) (c c' : Ctx) (ρ : JEnv) (σ γ : Env) : Prop := Body.At (tsSide R M) [] c ρ σ c' ρ σ γ ∧ c'.vars = c.vars
theorem Tells.refl (h : Body.Ghost (tsSide R M) c ρ σ γ) : Tells R M c c ρ σ γ := ⟨.start h, rfl⟩
theorem Tells.trans {c1} (h : Tells R M c c1 ρ σ γ) (h' : Tells R M c1 c' ρ σ γ) : Tells R M c c' ρ σ γ := ⟨h.1.into h'.1, h'.2.trans h.2⟩
theorem know_ok (h : Body.Ghost (tsSide R M) c ρ σ γ) (hk : DEv K ρ k (.str s)) (ht : decide (s = n) = t) : Tells R M c (know c k n t) ρ σ γ := by
  unfold know; split
  · rename_i p hp
    have hs := h.state; have hl := (key_look hk hp).2
    refine ⟨⟨⟨{ hs with facts := ?_, named := ?_, still := ?_ }, h.clear⟩, .refl h, ⟨fun _ _ h => h, fun _ h => h, fun _ _ h => h, fun _ _ _ h h' => by rw [h] at h'; cases h'⟩, hs.used⟩, rfl⟩
    · intro p' t' m ns hm w v d a b s'
      rcases List.mem_cons.1 hm with e | hm
      · cases e; rw [hl] at a; cases a
        rw [text_data] at b; cases b
        simp [Is]
      · exact hs.facts p' t' m ns hm w v d a b s'
    · intro p' t' m ns hm w d a b
      rcases List.mem_cons.1 hm with e | hm
      · cases e; rw [hl] at a; cases a; rintro _ ⟨⟩; exact ht
      · exact hs.named p' t' m ns hm w d a b
    · exact fun _ _ _ _ _ _ h => by cases h
  · exact .refl h
theorem learn_ok (h : Body.Ghost (tsSide R M) c ρ σ γ) (hq : DEv K ρ q (.bool t)) : Tells R M c (learn c q t) ρ σ γ := by
  unfold learn; split
  · generalize hj : J.bool t = j at hq; cases hq with | eqs hk => cases hj; exact know_ok h hk rfl
  · exact .refl h
theorem others_ok (hk : DEv K ρ k (.str s)) (h : Body.Ghost (tsSide R M) c ρ σ γ) : ∀ {cs : List (String × To)}, cs.lookup s = none →
    Tells R M c (cs.foldr (fun p c => know c k p.1 false) c) ρ σ γ
  | [], _ => .refl h
  | (m, _) :: cs, hn => by
    simp only [List.lookup] at hn; split at hn
    · cases hn
    · rename_i hm
      have h1 := others_ok hk h hn
      exact h1.trans (know_ok h1.1.ghost hk (decide_eq_false (by simpa using hm)))

/-! ## `if` and `switch` -/

omit [JHost] in
theorem does (hD : Body.Does (tsSide R M) c ρ σ yes Q) (h : yes c' = some a) (hm : Tells R M c c' ρ σ []) : BRuns M σ a Q := hD _ _ _ _ h hm.1 hm.2 rfl
theorem tell_ok (h : Body.Ghost (tsSide R M) c ρ σ γ) (hq : DEv K ρ q (.bool t)) {t'} (ht : tellQ c q = some t') : t = t' := by
  unfold tellQ at ht; split at ht
  · generalize hj : J.bool t = j at hq; cases hq with | eqs hk => cases hj; exact told_ok h.state hk ht
  · cases ht

omit [JHost] in
theorem arms_ok {F : String × To → Option (String × List S × Bool)} (hF : ∀ p a, F p = some a → a.1 = p.1) : ∀ {cs : List (String × To)} {as}, cs.mapM F = some as →
    as.map (·.1) = cs.map (·.1) ∧ ∀ s b, cs.lookup s = some b → ∃ a, F (s, b) = some a ∧ as.lookup s = some a.2
  | [], as, h => by cases h; exact ⟨rfl, nofun⟩
  | (m, y) :: cs, as, h => by
    rw [List.mapM_cons] at h
    obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨as, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨i1, i2⟩ := arms_ok hF h2
    have ha := hF _ _ h1; obtain ⟨a1, a2⟩ := a; dsimp only at ha; subst ha
    refine ⟨by rw [List.map_cons, List.map_cons, i1], fun s b hb => ?_⟩
    simp only [List.lookup] at hb ⊢
    split at hb
    · rename_i e; cases hb; cases eq_of_beq e; exact ⟨_, h1, by simp⟩
    · rename_i e; obtain ⟨a, h3, h4⟩ := i2 s b hb; exact ⟨a, h3, h4⟩

/-- **TypeScript's tests and `switch` do what the general proof asks.** -/
theorem splits_ok : Body.SplitsOk (tsSide R M) K (Body.Good (tsSide R M) K) splits where
  branch_normal _ _ := trivial
  guard_normal _ _ := trivial
  cases_normal _ _ _ := trivial
  branch {r c q yes no rest b ρ σ γ t Q} hr h _ _ _ hg hf hq hD := by
    obtain rfl : γ = [] := List.map_eq_nil_iff.1 hf
    obtain ⟨more, hm, h⟩ := Option.bind_eq_some_iff.1 h
    have D := hD _ _ hm rfl
    unfold branch at h; split at h
    · rename_i t' ht
      obtain rfl := tell_ok hg hq ht
      obtain ⟨b', h1, h⟩ := Option.bind_eq_some_iff.1 h
      cases h; exact (does D h1 (.refl hg)).braces.app
    · obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b1, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b2, h3, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      obtain ⟨_, _, hx, _, hv⟩ := hr _ _ _ _ _ _ hg.state h1 _ hq
      cases hv
      have hl := learn_ok hg hq
      obtain ⟨e, d, p⟩ : BRuns M σ (if t then b1 else b2) _ := by cases t; exact does D h3 hl; exact does D h2 hl
      exact BRuns.app (a := [_]) ⟨_, d.ifS hx (by cases b2 <;> rfl), p.pop⟩
  guard {r c q yes no b ρ σ γ t Q} hr h _ _ hg hf hq h1 h2 := by
    obtain rfl : γ = [] := List.map_eq_nil_iff.1 hf
    change ifLeaves r c q yes no = some b at h
    unfold ifLeaves at h; split at h
    · rename_i ht
      obtain rfl := tell_ok hg hq ht
      obtain ⟨b1, h3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b2, h4, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      have := does (h1 rfl) h3 (.refl hg)
      refine BRuns.leaves (BRuns.braces (this.mono fun r h => ?_))
      cases r with
      | ret => exact ⟨nofun, h.2⟩
      | cont => exact fun σ2 h2 => ⟨nofun, h.2 σ2 h2⟩
      | val v σ1 => exact absurd rfl (h.1 v σ1)
    · rename_i ht
      obtain rfl := tell_ok hg hq ht
      exact does (h2 rfl) h (.refl hg)
    · obtain ⟨x, h3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b1, h4, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b2, h5, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      obtain ⟨_, _, hx, _, hv⟩ := hr _ _ _ _ _ _ hg.state h3 _ hq
      cases hv
      cases t with
      | false => exact (does (h2 rfl) h5 (.refl hg)).step (a := [_]) (runs_ifF hx)
      | true =>
        obtain ⟨e, d, p⟩ := does (h1 rfl) h4 (learn_ok hg hq)
        refine BRuns.leaves (a := [_]) ⟨_, d.ifS (B := none) (b := []) hx rfl, ?_⟩
        cases e with
        | ret => exact ⟨nofun, p.2⟩
        | cont => exact ⟨nofun, p.2 _ Left.pop⟩
        | brk => exact p
        | next => exact absurd rfl (p.1 _ _)
  cases {last lv ld r c la k cs no rest b ρ σ γ s Q} hr h hnd _ _ hld _ _ hg hf hk hD hD' := by
    obtain rfl : γ = [] := List.map_eq_nil_iff.1 hf
    obtain ⟨more, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨d, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨arms, h3, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨_, _, hx, _, hv⟩ := hr _ _ _ _ _ _ hg.state h1 _ hk
    cases hv
    generalize hP : Then (more = []) Val.far (BRuns M · more Q) Q = P
    -- the body that is chosen, and whether it leaves
    have D : Body.Does (tsSide R M) c ρ σ ((cs.lookup s).getD no) fun r => (lv s = true → ∀ v σ1, r ≠ .val v σ1) ∧ Flow.Body.After σ P r := by
      cases hl : lv s with
      | false => exact fun c1 b1 σ1 γ1 a1 a2 a3 a4 => (hP ▸ hD hl _ _ hm rfl c1 b1 σ1 γ1 a1 a2 a3 a4 : BRuns M σ1 b1 (Flow.Body.After σ P)).mono fun _ h => ⟨nofun, h⟩
      | true =>
        intro c1 b1 σ1 γ1 a1 a2 a3 a4
        refine BRuns.mono (fun r h => ?_) (hD' hl c1 b1 σ1 γ1 a1 a2 a3 a4)
        subst hP; cases r with
        | val v σ1 => exact absurd rfl (h.1 v σ1)
        | ret | cont => exact ⟨fun _ => nofun, h.2⟩
    obtain ⟨names, arm⟩ := arms_ok (fun p a h => by
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; rfl) h3
    have hnd' : (arms.map (·.1)).Nodup := names ▸ (List.Sublist.map _ List.filter_sublist).nodup hnd
    obtain ⟨body, hb, hbody⟩ : ∃ body, (arms.lookup s).getD (d, ld) = (body, lv s) ∧ BRuns M σ body fun r => (lv s = true → ∀ v σ1, r ≠ .val v σ1) ∧ Flow.Body.After σ P r := by
      cases hc : cs.lookup s with
      | none =>
        rw [hc] at D
        refine ⟨d, ?_, does D h2 (others_ok hk hg hc)⟩
        rw [lookup_none (cs := arms) (by
          rw [names]; intro h; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          rw [List.lookup_eq_none_iff] at hc; simpa using hc p (List.mem_filter.1 hp).1), hld hc]; rfl
      | some y =>
        rw [hc] at D
        have hm := Tree.lookup_mem hc
        have ht : told c k s ≠ some false := fun h => by have := told_ok hg.state hk h; simp at this
        obtain ⟨a, h, ha⟩ := arm _ _ (Tree.lookup_of_mem ((List.Sublist.map _ List.filter_sublist).nodup hnd) (List.mem_filter.2 ⟨hm, by simpa using ht⟩))
        obtain ⟨b', h4, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        exact ⟨b', by rw [ha]; rfl, does D h4 (know_ok hg hk (decide_eq_true rfl))⟩
    obtain ⟨e, he, q⟩ := hbody
    have q' : e.is (Flow.Body.After σ P) := q.mono fun _ h => h.2
    obtain ⟨e', q', he'⟩ := switch_does (G := (·.is P)) hx hnd' hb he q'.pop (fun _ => q'.here) (fun hl => by
      cases e with
      | next => exact absurd rfl (q.1 hl _ _)
      | _ => rfl) q.brk
    exact BRuns.app (hP ▸ ⟨e', he', q'⟩)

/-- **What `write` writes for statements does what they do.** -/
theorem write_ok (hr : Body.Good (tsSide R M) K r) (T : Ty) (n : Nat) : Body.GoOk (tsSide R M) K T (write r T n) :=
  Body.sts_ok (fun _ => hr) (Body.branches_ok (fun _ => splits_ok) (fun _ => hr) fun _ _ _ => Body.nothing_ok) n

end Leanto.Backend.TypeScript
