import Leanto.Backend.Dyn.BodySide
import Leanto.Backend.Flow.BodyBranch
/-!
# `if` and `switch` in Python, Ruby and Java: a test, and what is known where it came out so
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn

variable [Verification.Lang] [JHost] [Hold] [Dy]
variable {W : W} {R : String → Prop} {K : Calls} {M : Module} {cx c : Cx} {ρ : JEnv} {σ γ : Flow.Body.Env (Option Val)} {d : Bool}

/-! ## What is asked of a language -/

export Flow (chosen)

/-- `h.switch` writes the case that the value of `k` takes. -/
def SwitchOk (sw : Switch) (W : Dyn.W) (R : String → Prop) (K : Calls) (M : Module) : Prop :=
  ∀ {r c k as d ss ρ σ s x}, Good W R K M r → sw r c k as d = some ss → State W R c ρ σ → DEv K ρ k (.str s) → Gives (stmts · M σ (chosen s d as)) x → Gives (stmts · M σ ss) x
structure HowOk (h : How) (W : Dyn.W) (R : String → Prop) (K : Calls) (M : Module) : Prop where
  before : ∀ {d cx}, Body.BeforeOk (bodySide W R d M cx) K h.before := by exact ⟨fun _ => rfl, nofun, nofun⟩
  switch : SwitchOk h.switch W R K M
  ifs : ∀ {x a b tt σ r}, Clear R σ → Evals M σ x (.bool tt) → Gives (stmts · M σ (if tt then a else b)) r → Gives (stmts · M σ (h.ifs x a b)) r := by exact fun _ h g => ss_one (st_if h (no_named h) g)
  given : ∀ {σ t x w v}, Evals M σ x v → Same W t w v → Evals M σ (h.given t x) v := by exact fun h _ => h
  typed : h.typed = none := by rfl

section
variable {how : How} {r : Rec} {q k : JE} {yes no : Cx → Option (List S)} {bm b : List S} {cs : List (String × (Cx → Option (List S)))} {la : Body.Tail} {c : Cx}
omit [Verification.Lang] [JHost] [Hold] [Dy]
theorem branchOf_is (h : branchOf how r c q yes no bm = some b) :
    ∃ x, r c boolTy q = some x ∧ ∃ a, yes (c.learn true q) = some a ∧ ∃ a', no (c.learn false q) = some a' ∧ how.ifs x a a' ++ bm = b := by
  simpa only [branchOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] using h
theorem guardOf_is (h : guardOf how r c q yes no = some b) :
    ∃ x, r c boolTy q = some x ∧ ∃ a, yes (c.learn true q) = some a ∧ ∃ a', no (c.learn false q) = some a' ∧ how.ifs x a [] ++ a' = b := by
  simpa only [guardOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] using h
theorem casesOf_is (h : casesOf how r c la k cs no bm = some b) :
    ∃ d, no ((cs.map fun p => (false, JE.eqs k p.1)).foldl (fun c (v, q) => c.learn v q) c) = some d ∧ ∃ arms, (cs.mapM fun p => (p.2 (c.learn true (.eqs k p.1))).bind fun b => some ([p.1], b)) = some arms ∧
      ∃ sw, how.switch r c k (Flow.merge oneSs (arms.filter fun a => !oneSs a.2 d)) d = some sw ∧ sw ++ bm = b := by
  simpa only [casesOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] using h
end

theorem body_learn (hW : W.okTypes = true ∧ cx.w = W) (h : Body.Ghost (bodySide W R d M cx) c ρ σ γ) {q b} (hq : DEv K ρ q (.bool b)) :
    Body.At (bodySide W R d M cx) [] c ρ σ (c.learn b q) ρ σ γ := by
  obtain ⟨a, a', e⟩ := learn_rest (e := q) (c := c) (b := b)
  have hs := h.state
  have hf := (Flow.learn_named (e := q) (c := c) (b := b)).1
  have hd : c.data = (bodySide W R d M cx).cx.data := funext fun t => (data_w hs.w t).trans (data_w hW.2 t).symm
  have hw : c.w = W := hs.w
  have hk : Kinds c.data (fun t w => ∃ v, Same W t w v) := by rw [show c.data = W.data from funext (data_w hw)]; exact same_kinds hW.1
  have kn := Flow.learn_knows hk ⟨fun p t k ns m w d' x y ⟨v, z⟩ => hs.facts p t k ns m w _ d' x (hd ▸ y) ⟨v, rfl, z⟩, fun p t k m w d' x y ⟨v, z⟩ => hs.nots p t k m w _ d' x (hd ▸ y) ⟨v, rfl, z⟩⟩ hq
  have hd' : (c.learn b q).data = (bodySide W R d M cx).cx.data := (funext fun t => by rw [← Flow.data_fixed, hf, Flow.data_fixed]).trans hd
  refine ⟨⟨{ hs with
    w := (congrArg Cx.w hf).trans hw, free := ?_, keeps := by rw [a']; exact hs.keeps, bound := by rw [a]; exact hs.bound, used := by rw [a, a']; exact hs.used
    only := by unfold Cx.has; rw [a, e]; exact hs.only, apart := by rw [a]; exact hs.apart, vars := by rw [a, e]; exact hs.vars
    facts := fun p t k ns m w _ d' x y ⟨v, _, z⟩ => kn.facts p t k ns m w d' x (hd' ▸ y) ⟨v, z⟩
    named := fun _ _ _ _ _ _ _ _ _ => trivial, still := nofun
    nots := fun p t k m w _ d' x y ⟨v, _, z⟩ => kn.nots p t k m w d' x (hd' ▸ y) ⟨v, z⟩ }, by rw [a, a']; exact h.clear⟩, .refl h,
    ⟨fun _ _ h => by rw [a]; exact h, fun _ h => by rw [a']; exact h, fun _ _ h => by rw [← e]; exact h, fun _ _ _ h h' => by rw [a, h'] at h; cases h⟩, hs.used⟩
  exact (congrArg (·.free) hf).trans rfl ▸ hs.free

theorem body_good (hW : W.okTypes = true ∧ cx.w = W) {r : Rec} (hr : Good W R K M r) : Body.Good (bodySide W R d M cx) K r := fun _ _ _ _ _ _ hs hx _ hw _ ht =>
  let ⟨v, a, s⟩ := hr (body_state hW hs ht) hx hw
  ⟨v, a, v, rfl, s⟩
theorem test_runs (hW : W.okTypes = true ∧ cx.w = W) {r : Rec} (hr : Good W R K M r) (hg : Body.Ghost (bodySide W R d M cx) c ρ σ γ) {q x tt} (hx : r c boolTy q = some x)
    (hf : γ.map (·.1) = []) (hq : DEv K ρ q (.bool tt)) (τ : Env) (ht : Has R σ τ) : Evals M τ x (.bool tt) := by
  obtain ⟨_, hv, _, e, s⟩ := Body.ghost_ev hg (body_good hW hr) hx hf hq τ ht
  cases e; obtain ⟨_, e, rfl⟩ := same_bool hW.1 s; cases e; exact hv
/-- `if`, where what the test chose does what is said. -/
theorem ifs_runs {how : How} (hH : HowOk how W R K M) {x a b tt} {Q : Flow.Body.Ctl (Option Val) → Prop} (hv : ∀ τ, Has R σ τ → Evals M τ x (.bool tt))
    (h : (bodySide W R d M cx).Runs σ (if tt then a else b) (Body.After σ Q)) : (bodySide W R d M cx).Runs σ (how.ifs x a b) Q := fun τ ht => by
  obtain ⟨r, r', g, l, q⟩ := h τ ht
  refine ⟨r, r', hH.ifs ht.clear (hv τ ht) g, l, ?_⟩
  cases r' with
  | ret => exact q
  | cont | val => exact q _ (.inl rfl)
theorem body_learns (hW : W.okTypes = true ∧ cx.w = W) : ∀ {qs : List (Bool × JE)} {c : Cx}, Body.Ghost (bodySide W R d M cx) c ρ σ γ → (∀ p ∈ qs, DEv K ρ p.2 (.bool p.1)) →
    Body.At (bodySide W R d M cx) [] c ρ σ (qs.foldl (fun c (v, q) => c.learn v q) c) ρ σ γ ∧ (qs.foldl (fun c (v, q) => c.learn v q) c).vars = c.vars
  | [], _, h, _ => ⟨.start h, rfl⟩
  | (_, _) :: _, _, h, hq =>
    have h1 := body_learn hW h (hq _ (.head _))
    let ⟨h2, e⟩ := body_learns hW h1.ghost fun p hp => hq p (.tail _ hp)
    ⟨h1.into h2, e.trans learn_rest.1⟩
/-- `switch`, where the chosen case does what is said. -/
theorem switch_runs {how : How} (hH : HowOk how W R K M) (hW : W.okTypes = true ∧ cx.w = W) {r : Rec} (hr : Good W R K M r) (hg : Body.State (bodySide W R d M cx) c ρ σ) {k as e ss s}
    (hw : how.switch r c k as e = some ss) (hk : DEv K ρ k (.str s)) {b : List S} (he : chosen s e as = b) {Q : Flow.Body.Ctl (Option Val) → Prop}
    (h : (bodySide W R d M cx).Runs σ b (Body.After σ Q)) : (bodySide W R d M cx).Runs σ ss Q := fun τ ht => by
  subst he
  obtain ⟨r, r', g, l, q⟩ := h τ ht
  refine ⟨r, r', hH.switch hr hw (body_state hW hg ht) hk g, l, ?_⟩
  cases r' with
  | ret => exact q
  | cont | val => exact q _ (.inl rfl)
theorem splits_ok {how : How} (hH : HowOk how W R K M) (hW : W.okTypes = true ∧ cx.w = W) : Body.SplitsOk (bodySide W R d M cx) K (Good W R K M) ⟨branchOf how, guardOf how, casesOf how⟩ where
  branch_normal _ _ := trivial
  branch_free _ h := h
  guard_normal _ _ := trivial
  branch {r c q yes no bm b ρ σ γ tt Q} hr h _ _ _ hg hf hq hD := by
    replace h := branchOf_is h
    obtain ⟨x, hx, a, ha, a', ha', rfl⟩ := h
    refine (bodySide W R d M cx).run_seq trivial (ifs_runs hH (test_runs hW hr hg hx hf hq) ?_)
    cases tt
    · exact hD _ _ _ _ ha' (body_learn hW hg hq) learn_rest.1 hf
    · exact hD _ _ _ _ ha (body_learn hW hg hq) learn_rest.1 hf
  guard {r c q yes no b ρ σ γ tt Q} hr h _ _ hg hf hq h1 h2 := by
    replace h := guardOf_is h
    obtain ⟨x, hx, a, ha, a', ha', rfl⟩ := h
    refine (bodySide W R d M cx).run_seq trivial (ifs_runs hH (test_runs hW hr hg hx hf hq) ?_)
    cases tt
    · refine (bodySide W R d M cx).run_empty fun σ2 e => .inr ⟨.inl rfl, ?_⟩
      have e : σ2 = σ := by simpa [Flow.Body.pop] using e
      rw [e]; exact h2 rfl _ _ _ _ ha' (body_learn hW hg hq) learn_rest.1 hf
    · refine (bodySide W R d M cx).run_mono (fun r h => ?_) (h1 rfl _ _ _ _ ha (body_learn hW hg hq) learn_rest.1 hf)
      cases r with
      | val v σ1 => exact absurd rfl (h.1 v σ1)
      | ret | cont => exact h.2
  cases_normal _ _ _ := trivial
  cases_free _ h := h
  cases {r c la k cs no bm b ρ σ γ s Q} hr h hn _ _ _ hg hf hk hD := by
    obtain rfl : γ = [] := List.map_eq_nil_iff.1 hf
    replace h := casesOf_is (la := la) h
    obtain ⟨dl, h1, arms, h2, sw, h3, rfl⟩ := h
    obtain ⟨i1, i2, i3⟩ := Flow.arms_ok (n := s) (d := dl) (fun p a h => by obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; rfl) h2
    have single := Flow.Single.of hn i1
    have one : ∀ {a b}, Flow.Alike oneSs a b → a = b := fun h => h.elim id oneSs_eq
    have e := (one (Flow.chosen_merge (n := s) (d := dl) (single.filter fun a => !oneSs a.2 dl))).trans (one (Flow.chosen_filter single)).symm
    have test : ∀ m, DEv K ρ (.eqs k m) (.bool (decide (s = m))) := fun m => .eqs hk
    cases hc : cs.lookup s with
    | none =>
      refine (bodySide W R d M cx).run_seq trivial (switch_runs hH hW hr hg.state h3 hk (e.trans (i3 hc)) ?_)
      rw [hc] at hD
      obtain ⟨a1, a2⟩ := body_learns hW hg (qs := cs.map fun p => (false, JE.eqs k p.1)) fun p hp => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
        have := test a.1; rwa [decide_eq_false] at this
        rintro rfl; rw [List.lookup_eq_none_iff] at hc; simpa using hc a ha
      exact hD _ _ _ _ h1 a1 a2 rfl
    | some b0 =>
      rw [hc] at hD
      obtain ⟨a, h5, h6⟩ := i2 _ hc
      obtain ⟨b', h7, h8⟩ := Option.bind_eq_some_iff.1 h5; cases h8
      refine (bodySide W R d M cx).run_seq trivial (switch_runs hH hW hr hg.state h3 hk (e.trans h6) ?_)
      exact hD _ _ _ _ h7 (body_learn hW hg (by simpa using test s)) learn_rest.1 rfl

/-- **What `write` writes for statements does what they do, in Python, Ruby and Java.** -/
theorem write_ok {wr : Wr} {before switch declares ifs given} (hH : HowOk ⟨before, switch, declares, ifs, given, none⟩ W R K M) (hW : W.okTypes = true ∧ cx.w = W) (hr : ∀ n, Good W R K M (ex wr n)) (T : Ty) (n : Nat) :
    Body.GoOk (bodySide W R declares M cx) K T (write wr ⟨before, switch, declares, ifs, given, none⟩ T n) := by
  have hg : ∀ n, Good W R K M fun c t e => (ex wr n c t e).map (given t) := fun n _ _ _ _ _ _ _ hs h hw => by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨v, a, s⟩ := hr n hs hx hw
    exact ⟨v, hH.given a s, s⟩
  exact body_ok hW hg (Body.parting_ok hH.before (Body.branches_ok (splits_ok hH hW) hr fun _ _ _ => Body.nothing_ok)) n
end Leanto.Backend.Dyn.Tree
