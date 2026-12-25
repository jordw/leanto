import Leanto.Backend.Dyn.ExprProof
import Leanto.Backend.Dyn.Stmts
import Leanto.Backend.Flow.FnProof
/-!
# What Python, Ruby and Java do alike in statements

`flow_ok`: what the shared proof of statements (Flow/StmtProof.lean) asks, where a language's way to write a `switch`, and what is
done to the tree first, do what is asked of them (`HowOk`).
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn

export Flow (chosen)

variable [Verification.Lang] [JHost] [Hold] [Dy]

section
variable {M : Module} {σ : Env}
omit [Verification.Lang] [JHost] [Hold] in
theorem ss_one {s : S} {r} (h : Gives (stmt · M σ s) r) : Gives (stmts · M σ [s]) r := by
  cases r with
  | next => exact ss_cons h ss_nil
  | ret => exact ss_leave h nofun
  | cont => exact ss_leave h nofun
omit [Verification.Lang] [JHost] [Hold] in
/-- A test that names what it finds is no value. -/
theorem no_named {q v} (h : Evals M σ q v) : ∀ e ts y, q ≠ .isA e ts (some y) := by
  rintro e ts y rfl
  obtain ⟨n, h⟩ := h; have h := h (n + 1) (by omega); simp [eval] at h
end

def down : Flow.Ctl Val → Ctl | .next σ => .next σ | .ret v => .ret v | .cont σ => .cont σ
/-- A language of these, where what is said of the whole file is `cx`. -/
def side (W : W) (R : String → Prop) (M : Module) (cx : Cx) (h : W.okTypes = true ∧ cx.w = W) : Flow.Side Val where
  Ev := Evals M
  Run σ ss r := Gives (stmts · M σ ss) (down r)
  nil := ss_nil
  app := ss_append
  stop h hr := ss_append_leave h fun σ1 e => by rename_i r; cases r <;> cases e; exact hr _ rfl
  cont := ss_one st_cont
  Same := Same W
  cx := cx
  R := R
  kinds := by rw [show cx.data = W.data from funext (data_w h.2)]; exact same_kinds h.1
  own := False

/-! ## What is asked of a language -/

/-- `h.switch` writes the case that the value of `k` takes. -/
def SwitchOk (sw : Switch) (W : W) (R : String → Prop) (K : Calls) (M : Module) : Prop :=
  ∀ {r c k as d ss ρ σ s x}, Good W R K M r → sw r c k as d = some ss → State W R c ρ σ → DEv K ρ k (.str s) → Gives (stmts · M σ (chosen s d as)) x → Gives (stmts · M σ ss) x
structure HowOk (h : How) (W : W) (R : String → Prop) (K : Calls) (M : Module) : Prop where
  before : ∀ {cx hW N}, Flow.BeforeOk (side W R M cx hW) N K h.before := by exact ⟨fun _ => rfl, nofun⟩
  switch : SwitchOk h.switch W R K M
  ifs : ∀ {x a b tt σ r}, Clear R σ → Evals M σ x (.bool tt) → Gives (stmts · M σ (if tt then a else b)) r → Gives (stmts · M σ (h.ifs x a b)) r := by exact fun _ h g => ss_one (st_if h (no_named h) g)
  given : ∀ {σ t x w v}, Evals M σ x v → Same W t w v → Evals M σ (h.given t x) v := by exact fun h _ => h
  typed : h.typed = none := by rfl

/-! ## All -/

variable {wr : Wr} {how : How} {W : W} {R : String → Prop} {N : Flow.Names} {K : Calls} {M : Module} {cx c : Cx} {hW : W.okTypes = true ∧ cx.w = W} {ρ : JEnv} {σ : Env} {T : Ty}

omit [Verification.Lang] [JHost] in
theorem state (hs : Flow.At (side W R M cx hW) N c ρ σ) : State W R c ρ σ :=
  ⟨(congrArg Cx.w hs.fixed).trans hW.2, hW.1, hs.clear, hs.vars, hs.knows⟩
theorem write_ok {r : Rec} (hr : Good W R K M r) : Flow.WriteOk (side W R M cx hW) N K (write r) := by
  intro c sure t e l p x ρ σ w h hs he
  obtain ⟨x, h, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  obtain ⟨v, hv, sv⟩ := hr (state hs) h he
  exact ⟨σ, v, ss_nil, fun _ h => h, fun _ _ => rfl, hs.clear, nofun, fun _ => ⟨rfl, rfl⟩, hv, sv⟩
/-- What was written, where these tests came out so. -/
theorem within_ok {go : Flow.Go} {last b ss} {qs : List (Bool × JE)} (hgo : Flow.GoOk (side W R M cx hW) N K T go) (h : go (qs.foldl (fun c (v, q) => c.learn v q) c) last b = some ss)
    (hq : ∀ p ∈ qs, DEv K ρ p.2 (.bool p.1)) : Flow.Right (side W R M cx hW) N K T c last b ρ ss := fun _ _ hs hd => by
  obtain ⟨a1, a2, a3, a4⟩ := hs.learns hq
  obtain ⟨r, g, k⟩ := hgo _ _ _ _ _ h _ _ a1 hd
  exact ⟨r, g, k.same a2 a3 a4 (fun _ _ => rfl) .refl⟩
theorem flow_ok (hH : HowOk how W R K M) (hF : Flow.Fit (side W R M cx hW) N) :
    Flow.HowOk (side W R M cx hW) N K T (fun ex => ∃ r, Good W R K M r ∧ ex = write r) how.flow where
  before := hH.before
  given := hH.given
  ret h _ := ss_one (st_ret h)
  set h _ _ := ⟨_, ss_one (st_set h), look_cons_eq, fun z hz => look_cons_ne hz, nofun⟩
  first := fun h _ _ hv _ a b => by
    simp only [How.flow, How.first, hH.typed] at h; cases h; exact ⟨_, ss_cons (st_set hv) a, b⟩
  decl := fun {go c last x y u t b ss ρ σ o} hgo h hx hN hs hd => by
    simp only [How.flow, How.type, hH.typed, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨more, hm, rfl⟩ := h
    cases hd with
    | decl hd =>
      have hpre : ∃ σ1, Gives (stmts · M σ (if how.declares then [.decl y "" none] else [])) (.next σ1) ∧ ∀ z, z ≠ y → σ1.lookup z = σ.lookup z := by
        cases how.declares
        · exact ⟨σ, ss_nil, fun _ _ => rfl⟩
        · exact ⟨_, ss_one st_none, fun z hz => look_cons_ne hz⟩
      obtain ⟨σ1, hpre, ho⟩ := hpre
      obtain ⟨r, a, b⟩ := Flow.new_ok (last := last) (t := u) (v := .unset) (c1 := { c.forget x with vars := (x, y, u) :: c.vars, unset := x :: c.unset }) hs hF (s := .decl x u) hN hx
        (fun h => h.elim (fun h => by simp at h) nofun) ho nofun (by rfl) (by rfl) (by rfl) (fun _ h => h) (by rfl) (fun z hz => by simp [hz]) (fun h => by simp at h) (fun _ => by simp [giving1]) hd (hgo _ _ _ _ _ hm)
      exact ⟨r, ss_append hpre a, b⟩
    | subRet h | subCont h | subNext h => cases h
  seq := fun h a b => by simp only [How.flow, How.seq, hH.typed] at h; cases h; exact ⟨_, _, rfl, a, b⟩
  within _ hgo h hq := within_ok hgo h hq
  test := fun {ex go c last q a a' b' l s ρ σ tt o} hx hgo h _ hb hs hq hd => by
    obtain ⟨r, hr, rfl⟩ := hx
    simp only [How.flow, reads_write, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, a1, h1, e⟩ := h
    cases e
    have hv := bool_does hr (state hs) hx hq
    refine ⟨fun _ h => h, ?_⟩
    cases tt
    · obtain ⟨r, g, k⟩ := hb rfl _ _ hs hd; exact ⟨r, hH.ifs hs.clear hv g, k⟩
    · obtain ⟨r, g, k⟩ := within_ok (qs := [(true, q)]) hgo h1 (fun p hp => by cases List.mem_singleton.1 hp; exact hq) _ _ hs hd; exact ⟨r, hH.ifs hs.clear hv g, k⟩
  switch := fun {ex go c last k cs d rest ss ρ σ o} hx hgo hnil h hs hd => by
    obtain ⟨r, hr, rfl⟩ := hx
    simp only [How.flow, reads_write, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨dl, h1, arms, h2, h⟩ := h
    split at h
    · cases h
    rename_i hn
    have hn : (cs.map (·.1)).Nodup := by simpa using hn
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨sw, h3, more, hm, rfl⟩ := h
    obtain ⟨b0, o1, hsel, h4, hj⟩ := sub_inv (by exact trivial) hd
    have hsel0 := hsel
    cases hsel with | @switch _ _ s _ _ hk =>
    obtain ⟨i1, i2, i3⟩ := Flow.arms_ok (n := s) (d := dl) (fun p a h => by obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; rfl) h2
    have single := Flow.Single.of hn i1
    have one : ∀ {a b}, Flow.Alike oneSs a b → a = b := fun h => h.elim id oneSs_eq
    have e := (one (Flow.chosen_merge (n := s) (d := dl) (single.filter fun a => !oneSs a.2 dl))).trans (one (Flow.chosen_filter single)).symm
    refine Flow.past_ok (la := last && rest.isEmpty) (l := c.taken) (fun _ h => h) hs hsel0 hj ?_ (fun h => ?_) fun _ _ => hgo _ _ _ _ _ hm
    · suffices hg : ∃ r, Gives (stmts · M σ (chosen s dl arms)) (down r) ∧ Flow.Ok (side W R M cx hW) T (last && rest.isEmpty) c (sets ((cs.lookup s).getD d)) (giving · ((cs.lookup s).getD d)) ρ σ o1 r by
        obtain ⟨r, g, k⟩ := hg
        exact ⟨r, hH.switch hr h3 (state hs) hk (by rw [e]; exact g), k⟩
      have test : ∀ m, DEv K ρ (.eqs k m) (.bool (decide (s = m))) := fun m => .eqs hk
      cases hc : cs.lookup s with
      | none =>
        rw [hc] at h4; rw [i3 hc]
        refine within_ok hgo h1 (fun p hp => ?_) _ _ hs h4
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
        have := test a.1; rwa [decide_eq_false] at this
        rintro rfl; rw [List.lookup_eq_none_iff] at hc; simpa using hc a ha
      | some b0 =>
        rw [hc] at h4
        obtain ⟨a, h5, h6⟩ := i2 _ hc
        obtain ⟨b', h7, h8⟩ := Option.bind_eq_some_iff.1 h5; cases h8
        rw [h6]
        refine within_ok (qs := [(true, .eqs k s)]) hgo h7 (fun p hp => ?_) _ _ hs h4
        cases List.mem_singleton.1 hp; simpa using test s
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨hl, rfl⟩ := h; exact ⟨hl, hnil _ _ _ hm⟩
end Leanto.Backend.Dyn.Tree
