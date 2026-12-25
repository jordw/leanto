import Leanto.Backend.Go.GoStmts
import Leanto.Backend.Go.GoStmtProof
import Leanto.Backend.Flow.StmtProof
/-!
# What Go does in its own way

`how_ok`: what the shared proof of statements (Flow/StmtProof.lean) asks of Go.
-/
namespace Leanto.Backend.Go.Stmts
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree hiding Cx
open Leanto.Backend.TypeScript (leaves)
open Leanto.Backend.Go (Data Kind)
open Check.Read Model
open Tree hiding Served arm_ok Names Go sts fn At After Ok Under Less Right GoOk Held Fit Code Out not_has past_less sub_ok right_nil sts_ok forget_unset settle settle_ok assuming assuming_ok test test_ok swBody swOn swBody_ok unused_ok
open Flow hiding Cx
attribute [local instance] goLang

def down : Flow.Ctl Val → Model.Ctl | .next σ => .next σ | .ret v => .ret v | .cont σ => .cont σ
/-- Go, where what is said of the whole file is `cx`. -/
def side (W : W) (M : Module) (cx : Cx) (h : W.ok = true ∧ Cx.w cx = W) : Side Val where
  Ev := Evals M
  Run σ ss r := Gives (stmts · M σ ss) (down r)
  nil := gives_nil
  app := gives_app
  stop h hr := gives_stop (fun σ1 e => by rename_i r; cases r <;> cases e; exact hr _ rfl) h
  cont := gives_one ((Gives.const rfl).succ fun _ => by rw [stmt]; rfl)
  Same := Same W
  cx := cx
  R y := y ∈ W.reserved
  kinds := {
    tag := fun ⟨_, a⟩ hd hw ho => .inl <| tag_tagged h.1 a (by rwa [Tree.data_w h.2] at hd) hw ho
    one := fun ⟨_, a⟩ hd ht => is_one h.1 a (by rwa [Tree.data_w h.2] at hd) ht }
  own := True

variable [JHost] {W : W} {N : Names} {K : Calls} {M : Module} {cx c c' c1 : Cx} {hW : W.ok = true ∧ Cx.w cx = W} {ρ ρ' ρ1 : JEnv} {σ σ' σ1 : Model.Env} {T t kt : Ty} {d : Data} {w : J}
  {v u : Val} {x y n : String} {A : List String} {G : String → Bool} {last : Bool} {b b0 rest : List JS} {o o1 : Out} {r : Flow.Ctl Val} {ss a : List Check.Read.S} {ex : Write} {go : Flow.Go} {e k : JE}

local notation "L" => side W M cx hW

/-! ## What is known -/

section
omit [JHost]
theorem at_w (hs : At L N c ρ σ) : Cx.w c = W := (congrArg Tree.Cx.w hs.fixed).trans hW.2
theorem at_data (hs : At L N c ρ σ) (t : Ty) : c.data t = W.data t := Tree.data_w (at_w hs) t
theorem state (hF : Fit L N) (hf : ∀ l x, cx.free l x ∉ l) (hs : At L N c ρ σ) : State W c ρ σ where
  w := at_w hs
  ok := hW.1
  free := by rw [show c.free = cx.free from congrArg (a₁ := Flow.Cx.fixed c) (a₂ := cx) (fun c : Cx => c.free) hs.fixed]; exact hf
  reserved := (hs.taken trivial).1
  names := fun y hy h => by rw [in_vnames, hs.clear y h] at hy; cases hy
  used := fun x y t h => by obtain ⟨_, h⟩ := hs.names _ _ _ h; exact ⟨(hs.taken trivial).2 _ _ _ h, hF.clear _ _ _ h⟩
  once := hs.once
  only := hs.only
  apart := fun x x' y t t' h h' => by obtain ⟨_, h⟩ := hs.names _ _ _ h; obtain ⟨_, h'⟩ := hs.names _ _ _ h'; exact hF.apart _ _ _ _ _ h h'
  vars := hs.vars
  facts := fun p t k y hm w v d a b e => hs.knows.facts p t k y hm w d a (by rw [at_data hs]; exact b) ⟨v, e⟩
  named := hs.named
  still := fun p t k y hm => ⟨(hs.still p t k y hm).1, fun x t' h => by obtain ⟨_, h⟩ := hs.names _ _ _ h; exact (hs.still p t k y hm).2 _ _ h⟩
  nots := fun p t k hm w v d a b e => hs.knows.nots p t k hm w d a (by rw [at_data hs]; exact b) ⟨v, e⟩
/-- A new name, where one is needed. -/
theorem fresh (hf : ∀ l x, cx.free l x ∉ l) (hs : At L N c ρ σ) {x} : c.free c.taken x ∉ c.taken ∧ c.free c.taken x ≠ "_" := by
  have hf : ∀ l x, c.free l x ∉ l := by rw [show c.free = cx.free from congrArg (a₁ := Flow.Cx.fixed c) (a₂ := cx) (fun c : Cx => c.free) hs.fixed]; exact hf
  exact ⟨hf _ _, fun e => hf c.taken x (by rw [e]; exact (hs.taken trivial).1 _ (lits (by simp)))⟩
/-- More variables, of names that aren't in use. -/
theorem news (hs : At L N c ρ σ) {new : Model.Env} (hn : ∀ y ∈ new.map (·.1), y ∉ c.taken) :
    (∀ y, Held c y → (new ++ σ).lookup y = σ.lookup y) ∧ (∀ y, (side W M cx hW).R y → (new ++ σ).lookup y = none) ∧ ∀ A, Grew L c A ρ σ (new ++ σ) :=
  ⟨fun y h => look_app fun h' => hn y h' (hs.used trivial h), fun y h => by rw [look_app fun h' => hn y h' ((hs.taken trivial).1 y h)]; exact hs.clear y h,
    fun _ => hs.grew fun _ => ⟨_, List.map_append .., hn⟩⟩
theorem one (hs : At L N c ρ σ) (hy : y ∉ c.taken) : At L N c ρ ((y, u) :: σ) := by
  have := news (new := [(y, u)]) hs (by simpa using hy); exact hs.more (fun _ h => h) this.1 this.2.1
/-- What came with one name more. -/
theorem less (hs : At L N c ρ σ) (hy : y ∉ c.taken) (h : Ok L T last c1 A G ρ ((y, u) :: σ) o r) (hv : c1.vars = c.vars) (hu : c1.unset = c.unset) (hf : ∀ f ∈ c.facts, f ∈ c1.facts) :
    Ok L T last c A G ρ σ o r := by
  have := news (new := [(y, u)]) hs (by simpa using hy); exact h.same hv hu hf this.1 (this.2.2 _)
end
theorem fact (hs : At L N c ρ σ) {p} (hy : y ∉ c.taken) (he : DEv K ρ e w) (hp : key e = some p) (hv : Same W t w v) (hd : W.data t = some d) (hi : Is d n w) :
    At L N { c with facts := (p, t, n, some y) :: c.facts, taken := y :: c.taken } ρ ((y, v) :: σ) :=
  hs.fact (fun h => hy (hs.used trivial h)) (fun _ _ h => hy ((hs.taken trivial).2 _ _ _ h)) (fun h => hy ((hs.taken trivial).1 y h)) he hp hv ((at_data hs t).trans hd) hi
/-- What Go's `ex` writes. -/
theorem write_ok {r : Tree.Rec} (hF : Fit L N) (hf : ∀ l x, cx.free l x ∉ l) (hr : Good W K M r) (hq : ∀ c t e, Quiet (r c false t e)) : WriteOk L N K (write r) := by
  intro c sure t e l p x ρ σ w h hs he
  obtain ⟨⟨x, s⟩, h, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  obtain ⟨σ', v, st, hx, hv⟩ := hr _ _ _ _ _ _ _ _ (state hF hf hs) (fun _ h => h) he _ _ h
  obtain ⟨new, e, run⟩ := st.runs
  obtain ⟨more, rfl, hn⟩ := st.more
  obtain ⟨a, b, _⟩ := news hs hn
  refine ⟨_, v, ?_, st.taken, a, b, fun _ => ⟨_, List.map_append .., hn⟩, ?_, hx.now, hv⟩
  · rw [show s.before = new ++ [] by simpa using e]; exact run.gives gives_nil
  · rintro rfl; rw [hq _ _ _ _ _ _ h]; exact ⟨rfl, rfl⟩

/-! ## Blocks, and names that nothing uses -/

section
omit [JHost]
theorem leave (h : Ok L T last c A G ρ σ o r) : ∃ r', down r' = Model.Ctl.leave σ (down r) ∧ Ok L T last c A G ρ σ o r' := by
  have key : ∀ σ1, (∀ y, (side W M cx hW).R y → σ1.lookup y = none) → Grew L c A ρ σ σ1 → Swap L c A ρ σ σ1 (Model.pop σ σ1) := by
    intro σ1 hc hg
    obtain ⟨E, e, hE⟩ := hg trivial
    obtain ⟨new, old, rfl, h1, h2⟩ := List.map_eq_append_iff.1 e
    have hl : old.length = σ.length := by simpa using congrArg List.length h2
    have : Model.pop σ (new ++ old) = old := by simp [Model.pop, hl]
    rw [this]
    refine ⟨fun y hy => (look_app fun h => (hE y (h1 ▸ h)).1 hy).symm, fun y hy => ?_, fun _ => ⟨[], h2, nofun⟩⟩
    have := hc y hy; rwa [look_app fun h => (hE y (h1 ▸ h)).2 hy] at this
  cases r with
  | ret v => exact ⟨.ret v, rfl, h⟩
  | next σ1 => exact ⟨.next (Model.pop σ σ1), rfl, h.swap nofun fun _ a b => ⟨fun e => by cases e; exact ⟨_, rfl, key _ a b⟩, nofun⟩⟩
  | cont σ1 => exact ⟨.cont (Model.pop σ σ1), rfl, h.swap nofun fun _ a b => ⟨nofun, fun e => by cases e; exact ⟨_, rfl, key _ a b⟩⟩⟩
/-- One statement whose variables end with it. -/
theorem inside {s : Check.Read.S} (h : Gives (stmt · M σ s) (Model.Ctl.leave σ (down r))) (hr : Ok L T last c A G ρ σ o r) : ∃ r, (side W M cx hW).Run σ [s] r ∧ Ok L T last c A G ρ σ o r := by
  obtain ⟨r', e, h'⟩ := leave hr; exact ⟨r', by show Gives _ (down r'); rw [e]; exact gives_one h, h'⟩
theorem block_ok (h : (side W M cx hW).Run σ a r) (hr : Ok L T last c A G ρ σ o r) : ∃ r, (side W M cx hW).Run σ [.block a] r ∧ Ok L T last c A G ρ σ o r := inside (run_block h) hr
/-- What doesn't use a new name does the same without it. -/
theorem unused_ok (hu : usesS y ss = false) (hp : putsS y ss = false) (h : (side W M cx hW).Run ((y, v) :: σ) ss r) (hr : Ok L T last c A G ρ σ o r) :
    ∃ r', (side W M cx hW).Run σ ss r' ∧ Ok L T last c A G ρ σ o r' := by
  obtain ⟨n, h⟩ := h
  have e := h n (Nat.le_refl _)
  have := (without (y := y) (m := σ.length) (M := M) n).sts (.here (v := v) rfl) hu hp
  dsimp only at e; rw [e] at this
  generalize e' : stmts n M σ ss = b at this
  have up' : ∀ r', b = some (down r') → (side W M cx hW).Run σ ss r' := fun r' e1 => once_gives (fun n => (up n).sts _ _) (e'.trans e1)
  have key : ∀ σ1 σ2, Skip y σ.length σ1 σ2 → (∀ y, (side W M cx hW).R y → σ1.lookup y = none) → Grew L c A ρ σ σ1 → Swap L c A ρ σ σ1 σ2 := by
    intro σ1 σ2 hk hc hg
    obtain ⟨E, e, hE⟩ := hg trivial
    obtain ⟨A, B, a, b, l⟩ := Tree.Skip.names hk
    obtain ⟨rfl, rfl⟩ : A ++ [y] = E ∧ B = σ.map (·.1) := List.append_inj' (by rw [← e, a]; simp) (by simp [l])
    have hy := hE y (by simp)
    exact ⟨fun z hz => (hk.lookup fun e => hy.1 (e ▸ hz)).symm, fun z hz => by rw [← hk.lookup fun e => hy.2 (e ▸ hz)]; exact hc z hz,
      fun _ => ⟨A, b, fun z hz => hE z (List.mem_append_left _ hz)⟩⟩
  cases r with
  | ret v => cases this; exact ⟨.ret v, up' _ rfl, hr⟩
  | next σ1 => cases this with | next hk => exact ⟨.next _, up' (.next _) rfl, hr.swap nofun fun _ a b => ⟨fun e => by cases e; exact ⟨_, rfl, key _ _ hk a b⟩, nofun⟩⟩
  | cont σ1 => cases this with | cont hk => exact ⟨.cont _, up' (.cont _) rfl, hr.swap nofun fun _ a b => ⟨nofun, fun e => by cases e; exact ⟨_, rfl, key _ _ hk a b⟩⟩⟩
theorem seq_ok {more : List Check.Read.S} (h : (side W M cx hW).Run σ a r) (hr : Ok L T last c A G ρ σ o r) :
    ∃ a' r', sequence a more = a' ++ more ∧ (side W M cx hW).Run σ a' r' ∧ Ok L T last c A G ρ σ o r' := by
  unfold sequence; split
  · obtain ⟨r', g, k⟩ := block_ok h hr; exact ⟨_, r', rfl, g, k⟩
  · exact ⟨a, r, rfl, h, hr⟩
end

/-! ## Tests, and names for values whose constructor is known -/

/-- An expression with nothing before it. -/
theorem bare (hx : WriteOk L N K ex) {l p x} (h : ex c false t e = some (l, p, x)) (hs : At L N c ρ σ) (he : DEv K ρ e w) : ∃ v, Evals M σ x v ∧ Same W t w v := by
  obtain ⟨σ', v, a, _, _, _, _, b, d, g⟩ := hx h hs he
  rw [(b rfl).2] at a
  obtain ⟨m, a⟩ : Gives (stmts · M σ []) (.next σ') := a; have a := a (m + 1) (by omega); dsimp only at a; rw [stmts] at a
  cases a; exact ⟨v, d, g⟩
theorem settle_ok (hF : Fit L N) (hf : ∀ l x, cx.free l x ∉ l) (hx : WriteOk L N K ex) (hgo : GoOk L N K T go) : ∀ {es c' seen ss}, Cx.w c = W → settle ex go c last b c' seen es = some ss → (∀ e ∈ es, ∃ w, DEv K ρ e w) → Right L N K T c' last b ρ ss
  | [], c', seen, ss, _, h, _ => by unfold settle at h; exact hgo _ _ _ _ _ h
  | e :: es, c', seen, ss, hw, h, he => by
    have ih := fun {c' seen ss} (h : settle ex go c last b c' seen es = some ss) => settle_ok hF hf hx hgo hw h fun e h => he e (.tail _ h)
    unfold settle at h
    split at h
    · rename_i p t hp ht
      split at h
      · rename_i d hd
        rw [Tree.data_w hw] at hd
        split at h; · exact ih h
        rename_i hg; simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hg
        obtain ⟨⟨_, hu⟩, _⟩ := hg
        split at h; · exact ih h
        rename_i k n hk
        simp only [Option.bind_eq_bind] at h
        obtain ⟨⟨l, p, x⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ss', h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨h1, hput⟩ := keeps_eq h1
        intro σ o hs hD
        obtain ⟨w, hw'⟩ := he e (.head _)
        obtain ⟨hy, hy'⟩ := fresh hf hs (x := c.hint e)
        obtain ⟨v, hx, hv⟩ := bare hx h2 hs hw'
        have hi := known_ok (state hF hf hs) hd (.inr ⟨plain_of hW.1 hd (by rw [hu]; nofun), hu⟩) hv hw' hk
        obtain ⟨r, a, b⟩ := ih h1 _ o (fact hs hy hw' hp hv hd hi) hD
        have b := less hs hy b (by rfl) (by rfl) fun _ h => .tail _ h
        dsimp only at h
        split at h
        · cases h
          refine ⟨r, stmts_cons (run_decl (ev_cast hx ?_) hv.held hy') a, b⟩
          rw [show c.ctor d k = W.ctor d k by rw [← hw]; rfl]; exact is_ctor hW.1 hv hd hu hi
        · rename_i hno; cases h
          exact unused_ok (by simpa using hno) hput a b
      · exact ih h
    · exact ih h
/-- The statements where some tests came out as said. -/
theorem assuming_ok (hF : Fit L N) (hf : ∀ l x, cx.free l x ∉ l) (hx : WriteOk L N K ex) (hgo : GoOk L N K T go) {qs} (h : assuming ex go c last qs b = some ss) (h' : ∀ p ∈ qs, DEv K ρ p.2 (.bool p.1)) : Right L N K T c last b ρ ss := by
  intro σ o hs hd
  obtain ⟨a1, a2, a3, a4⟩ := hs.learns h'
  obtain ⟨r, h1, h2⟩ := settle_ok hF hf hx hgo (at_w hs) h (fun e he => by
    obtain ⟨p, hp, he⟩ := List.mem_flatMap.1 he
    exact hs.told (h' p hp) e he) σ o a1 hd
  exact ⟨r, h1, h2.same a2 a3 a4 (fun _ _ => rfl) .refl⟩
/-- `if q { a } else { b }` does what the branch that `q` chooses does. -/
theorem test_ok (hF : Fit L N) (hf : ∀ l x, cx.free l x ∉ l) (hx : WriteOk L N K ex) (hgo : GoOk L N K T go) 
    {q : JE} {a b' : List JS} {bs s : List Check.Read.S} {l} {tt : Bool} (h : test ex go c q a bs = some (l, s))
    (hb : tt = false → ∀ σ, At L N c ρ σ → ∃ r, (side W M cx hW).Run σ bs r ∧ Ok L T false c (sets b') (giving · b') ρ σ o r) (hs : At L N c ρ σ) (hv : DEv K ρ q (.bool tt))
    (hd : DSs K ρ (if tt then a else b') o) :
    (∀ y ∈ c.taken, y ∈ l) ∧ ∃ r, (side W M cx hW).Run σ s r ∧ Ok L T false c (sets (if tt then a else b')) (giving · (if tt then a else b')) ρ σ o r := by
  have plain : ∀ {l s}, testPlain ex go c q a bs = some (l, s) → (∀ y ∈ c.taken, y ∈ l) ∧ ∃ r, (side W M cx hW).Run σ s r ∧
      Ok L T false c (sets (if tt then a else b')) (giving · (if tt then a else b')) ρ σ o r := by
    intro l s h
    obtain ⟨⟨l, p, x⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a', h3, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨σ1, v, hs1, ht, hx', hsv, _, back⟩ := wrote hx h1 hs hv
    replace hsv : Same W boolTy (.bool tt) v := hsv
    obtain ⟨_, e, rfl⟩ := same_boolTy hW.1 hsv
    cases e
    have go : ∃ r, (side W M cx hW).Run σ1 [.ifS x a' bs] r ∧ Ok L T false c (sets (if tt then a else b')) (giving · (if tt then a else b')) ρ σ1 o r := by
      cases tt with
      | true =>
        obtain ⟨r, h4, h5⟩ := assuming_ok hF hf hx hgo (ρ := ρ) h3 (by simpa using hv) σ1 o hs1 hd
        exact inside (run_if hx' h4) (h5.same rfl rfl (fun _ h => h) (fun _ _ => rfl) .refl)
      | false =>
        obtain ⟨r, h4, h5⟩ := hb rfl σ1 (hs1.less hs)
        exact inside (run_if hx' h4) h5
    exact ⟨ht, back go⟩
  unfold test at h
  split at h
  · rename_i e n
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨d, hD, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    split at h; · exact plain h
    split at h; · cases h
    rename_i hn
    obtain ⟨⟨_, _, x⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ha, hput⟩ := keeps_eq ha
    cases h
    refine ⟨fun _ h => h, ?_⟩
    rw [at_data hs] at hD
    obtain ⟨hy, _⟩ := fresh hf hs (x := c.hint e)
    generalize c.free c.taken (c.hint e) = y at *
    generalize hj : J.bool tt = j at hv
    cases hv with | eqs hv => cases hv with | mem he ho =>
    cases hj
    obtain ⟨v, hx', hsv⟩ := bare hx h1 hs he
    obtain ⟨hpl, hu⟩ := tag_tagged hW.1 hsv hD rfl ho
    obtain ⟨k', fs, js, vs, h2, _, e', rfl, hi⟩ := is_union hW.1 hsv hD hpl hu
    cases e'; simp [List.lookup] at ho; subst ho
    have hk : n ∈ d.ctors.map (·.1) := by
      obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 (by rw [Option.isNone_iff_eq_none] at hn; exact hn); exact List.mem_map_of_mem (f := (·.1)) (lookup_mem hf)
    have hk' := List.mem_map_of_mem (f := (·.1)) (lookup_mem h2)
    have his : isOf (Val.data (W.ctor d k') ((fs.map (W.field ·.1)).zip vs)) [c.ctor d n] = some (decide (k' = n)) := by
      rw [(state hF hf hs).ctor]
      simp only [isOf, List.contains_cons, List.contains_nil, Bool.or_false, Option.some.injEq]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun e => ctor_inj hW.1 hD hk' hk e, fun e => by rw [e]⟩
    have wrap : ∀ {i o r A G}, Gives (stmt · M σ i) (Model.Ctl.leave σ (down r)) → Ok L T false c A G ρ σ o r → ∃ r, (side W M cx hW).Run σ [.block [i]] r ∧ Ok L T false c A G ρ σ o r :=
      fun a b => by obtain ⟨r, a, b⟩ := inside a b; exact block_ok a b
    by_cases hkn : k' = n
    · subst hkn
      simp only [decide_true, ite_true] at hd his ⊢
      have hs2 := fact (n := k') hs hy he hp hsv hD ((hi _).2 rfl)
      obtain ⟨r, h4, h5⟩ := hgo _ _ _ _ ρ ha _ o hs2 hd
      have h6 := less hs hy h5 (by rfl) (by rfl) fun _ h => .tail _ h
      split
      · exact wrap (run_is hx' his h4) h6
      · rename_i hno
        obtain ⟨r, h4, h5⟩ := unused_ok (by simpa using hno) hput h4 h6
        exact wrap (run_if (ev_is hx' his) h4) h5
    · simp only [hkn, decide_false, Bool.false_eq_true, ite_false] at hd his hb ⊢
      split
      · obtain ⟨r, h4, h5⟩ := hb trivial _ (one (u := .unset) hs hy)
        exact wrap (run_is hx' his h4) (less hs hy h5 rfl rfl fun _ h => h)
      · obtain ⟨r, h4, h5⟩ := hb trivial _ hs
        exact wrap (run_if (ev_is hx' his) h4) h5
  · exact plain h

/-! ## `switch` -/

/-- `ss` does what `b0` does, which ends as `o1`. -/
def Does (Z : Side Val) (N : Names) (T : Ty) (c : Cx) (b0 : List JS) (ρ : JEnv) (o1 : Out) (ss : List Check.Read.S) : Prop :=
  ∀ σ, At Z N c ρ σ → ∃ r, Z.Run σ ss r ∧ Ok Z T false c (sets b0) (giving · b0) ρ σ o1 r
/-- And it does if `y` is `v`. -/
def Served (Z : Side Val) (N : Names) (T : Ty) (c : Cx) (b0 : List JS) (ρ : JEnv) (o1 : Out) (y : String) (v : Val) (p : List Check.Read.S × Bool) : Prop :=
  (∀ σ, At Z N c ρ σ → ∃ r, Z.Run ((y, v) :: σ) p.1 r ∧ Ok Z T false c (sets b0) (giving · b0) ρ σ o1 r) ∧ (p.2 = false → Does Z N T c b0 ρ o1 p.1)
section
omit [JHost]
theorem Does.served (hy : y ∉ c.taken) (h : Does L N T c b0 ρ o1 ss) {u} : Served L N T c b0 ρ o1 y v (ss, u) :=
  ⟨fun σ hs => by obtain ⟨r, a, b⟩ := h _ (one hs hy); exact ⟨r, a, less hs hy b rfl rfl fun _ h => h⟩, fun _ => h⟩
theorem alike {a b : List Check.Read.S × Bool} (h : Alike a b) : Served L N T c b0 ρ o1 y v a ↔ Served L N T c b0 ρ o1 y v b := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact Iff.rfl
  · have h3 : ∀ n σ, stmts n M σ a.1 = stmts n M σ b.1 := fun n => (same_runs n).1 _ _ h2
    have : ∀ σ r, (side W M cx hW).Run σ a.1 r ↔ (side W M cx hW).Run σ b.1 r := fun σ r => by
      show Gives _ _ ↔ Gives _ _; simp only [h3]
    simp only [Served, Does, this, h1]
end
theorem arm_ok (hgo : GoOk L N K T go) (he : DEv K ρ e w) (hv : Same W kt w v) (hd : W.data kt = some d) {tagged : Bool} (hi : tagged = true → Is d n w)
    (hD : DSs K ρ b0 o1) {a : Arm} (h : swArm go c e kt y tagged (n, b0) = some a) (hy : y ∉ c.taken) : Served L N T c b0 ρ o1 y v a.2 := by
  unfold swArm at h; split at h
  · rename_i ht
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ss, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h1, hput⟩ := keeps_eq h1
    cases h
    have key : ∀ σ, At L N c ρ σ → ∃ r, (side W M cx hW).Run ((y, v) :: σ) ss r ∧ Ok L T false c (sets b0) (giving · b0) ρ σ o1 r := by
      intro σ hs
      obtain ⟨r, a, b⟩ := hgo _ _ _ _ ρ h1 _ o1 (fact hs hy he hq hv hd (hi ht)) hD
      exact ⟨r, a, less hs hy b (by rfl) (by rfl) fun _ h => .tail _ h⟩
    refine ⟨key, fun hu σ hs => ?_⟩
    obtain ⟨r, a, b⟩ := key σ hs
    exact unused_ok hu hput a b
  · obtain ⟨ss, h1, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact Does.served hy fun σ hs => hgo _ _ _ _ ρ h1 σ o1 hs hD

theorem swBody_ok (hF : Fit L N) (hf : ∀ l x, cx.free l x ∉ l) (hx : WriteOk L N K ex) (hgo : GoOk L N K T go) 
    {x : X} {tagged : Bool} {cs : List (String × List JS)} {dd : List JS} (h : swBody ex go c last k e tagged kt d x cs dd rest = some ss) (hs : At L N c ρ σ)
    (hxv : Evals M σ x v) (hsv : Same W kt w v) (hv : ∃ fl, v = .data (W.ctor d n) fl) (he : DEv K ρ e w) (hd : W.data kt = some d) (hn : n ∈ d.ctors.map (·.1))
    (hi : tagged = true → Is d n w) (hk : DEv K ρ k (.str n)) (hD : DSs K ρ ((cs.lookup n).getD dd) o1) (hj : Joins K ρ rest o1 o) :
    ∃ r, (side W M cx hW).Run σ ss r ∧ Ok L T last c (sets (.switch k cs dd :: rest)) (giving · (.switch k cs dd :: rest)) ρ σ o r := by
  have hb : DSel K ρ (.switch k cs dd) ((cs.lookup n).getD dd) := .switch hk
  generalize hb0 : (cs.lookup n).getD dd = b0 at *
  obtain ⟨hy, hy'⟩ := fresh hf hs (x := c.hint e)
  unfold swBody at h; dsimp only at h
  generalize c.free c.taken (c.hint e) = y at *
  obtain ⟨dl, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨arms, h2, h⟩ := Option.bind_eq_some_iff.1 h
  split at h; · cases h
  rename_i hg; simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, Decidable.not_not, List.any_eq_true, not_exists, not_and, Option.isNone_iff_eq_none] at hg
  obtain ⟨hnd, hct⟩ := hg
  obtain ⟨more, h3, h⟩ := Option.bind_eq_some_iff.1 h
  -- what comes after it
  have after : ∀ {a r}, (side W M cx hW).Run σ a r → Ok L T false c (sets b0) (giving · b0) ρ σ o1 r →
      ∃ r, (side W M cx hW).Run σ (a ++ more) r ∧ Ok L T last c (sets (.switch k cs dd :: rest)) (giving · (.switch k cs dd :: rest)) ρ σ o r := fun a b =>
    past_ok (l := c.taken) (fun _ h => h) hs hb hj ⟨_, a, b⟩ nofun fun _ _ => hgo _ _ _ _ _ h3
  -- what is done for `n`
  obtain ⟨a1, a2, a3⟩ := arms_ok (n := n) (dl := dl) (fun p a h => swArm_name h) h2
  have names1 : ∀ a ∈ arms, ∃ k ∈ cs.map (·.1), a.1 = [k] := by
    intro a ha
    have : a.1 ∈ cs.map fun p : String × List JS => [p.1] := a1 ▸ List.mem_map_of_mem (f := fun a : Arm => a.1) ha
    obtain ⟨p, hp, e⟩ := List.mem_map.1 this
    exact ⟨p.1, List.mem_map_of_mem (f := (·.1)) hp, e.symm⟩
  have nd : (arms.map (·.1)).Nodup := by
    rw [a1, show (fun p : String × List JS => [p.1]) = (fun n => [n]) ∘ (·.1) from rfl, ← List.map_map]
    exact List.Pairwise.map _ (fun _ _ h h' => h (by simpa using h')) hnd
  have hdl : cs.lookup n = none → Does L N T c b0 ρ o1 dl := by
    intro hno σ hs
    rw [hno] at hb0; cases hb0
    have run : ∀ {c' : Cx}, assuming ex go c' false (cs.map fun (n, _) => (false, .eqs k n)) dd = some dl → Right L N K T c' false dd ρ dl := fun h => by
      refine assuming_ok hF hf hx hgo h fun p hp => ?_
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
      have : n ≠ q.1 := by rintro rfl; exact absurd (List.mem_map_of_mem (f := (·.1)) hq') (fun h => by rw [in_vnames, hno] at h; cases h)
      have := DEv.eqs (s := q.1) hk; rwa [decide_eq_false ‹_›] at this
    split at h1
    · obtain ⟨r, a, b⟩ := run h1 σ o1 (hs.more (fun _ h => .tail _ h) (fun _ _ => rfl) hs.clear) hD
      exact ⟨r, a, b.same rfl rfl (fun _ h => h) (fun _ _ => rfl) .refl⟩
    · exact run h1 σ o1 hs hD
  have serve : Served L N T c b0 ρ o1 y v (chosen n dl arms) := by
    cases hc : cs.lookup n with
    | none => rw [a3 hc]; exact (hdl hc).served hy
    | some b =>
      obtain ⟨a, h4, h5⟩ := a2 b hc
      rw [hc] at hb0; cases hb0
      rw [h5]; exact arm_ok hgo he hsv hd hi hD h4 hy
  have single : ∀ a ∈ arms, ∃ k, a.1 = [k] := fun a h => by obtain ⟨k, _, e⟩ := names1 a h; exact ⟨k, e⟩
  replace serve := (alike (chosen_filter (n := n) (dl := dl) nd single)).1 serve
  have sub := List.filter_sublist (p := fun a : Arm => a.2.2 || !sameSs a.2.1 dl) (l := arms)
  generalize arms.filter (fun a => a.2.2 || !sameSs a.2.1 dl) = arms' at *
  have nd' := nd.sublist (sub.map (·.1))
  have single' : ∀ a ∈ arms', ∃ k, a.1 = [k] := fun a h => single a (sub.subset h)
  -- several cases
  have several : ∀ {ss}, ss = S.switch x ((merge arms').map fun (ns, ss, _) => (ns.map fun n => .id (c.ctor d n), none, if arms'.any (·.2.2) then .decl y "" (some x) :: ss else ss))
        (some (if arms'.any (·.2.2) then .decl y "" (some x) :: dl else dl)) :: more →
      ∃ r, (side W M cx hW).Run σ ss r ∧ Ok L T last c (sets (.switch k cs dd :: rest)) (giving · (.switch k cs dd :: rest)) ρ σ o r := by
    rintro _ rfl
    have hm := chosen_merge (n := n) (dl := dl) (gs := []) nd' single' rfl
    replace serve := (alike hm).2 serve
    rw [← merge_eq] at hm serve
    have mem : ∀ g ∈ merge arms', ∀ k ∈ g.1, k ∈ d.ctors.map (·.1) := by
      intro g hg k hk
      rcases merge_mem g hg k hk with ⟨_, h, _⟩ | ⟨a, ha, h⟩
      · cases h
      · obtain ⟨k', h5, h6⟩ := names1 a (sub.subset ha)
        rw [h6] at h; simp at h; subst h
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h5
        obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 (hct p hp)
        exact List.mem_map_of_mem (f := (·.1)) (lookup_mem hf)
    obtain ⟨fl, rfl⟩ := hv
    have cc := case_chosen (body := fun ss => if arms'.any (·.2.2) = true then S.decl y "" (some x) :: ss else ss) (dl := dl) (fl := fl) hW.1 hd hn (C := c.ctor d) (fun k => (state hF hf hs).ctor d k) mem
    have hrun : ∃ r, (side W M cx hW).Run σ (if arms'.any (·.2.2) = true then S.decl y "" (some x) :: (chosen n dl (merge arms')).1 else (chosen n dl (merge arms')).1) r ∧
        Ok L T false c (sets b0) (giving · b0) ρ σ o1 r := by
      split
      · obtain ⟨r, a, b⟩ := serve.1 σ hs
        exact ⟨r, stmts_cons (run_decl hxv hsv.held hy') a, b⟩
      · rename_i hno
        refine serve.2 ?_ σ hs
        have none : ∀ a ∈ arms', a.2.2 = false := by simpa using hno
        have e : (chosen n dl (merge arms')).2 = (chosen n dl arms').2 := by rcases hm with e | e; exact congrArg (·.2) e; exact e.1
        rw [e]; unfold chosen; split
        · rename_i hf; exact none _ (List.mem_of_find?_eq_some hf)
        · rfl
    obtain ⟨r, a, b⟩ := hrun
    obtain ⟨r, a, b⟩ := inside (run_switch hxv cc a) b
    exact after a b
  -- the only case
  have only : ∀ {m b fs a}, arms' = [a] → cs.filter (fun (n, _) => arms'.any (·.1 == [n])) = (m, b) :: fs → (n = m → b0 = b) ∧ (n ≠ m → Does L N T c b0 ρ o1 dl) := by
    rintro m b fs a rfl hf
    have hm : (m, b) ∈ cs.filter (fun (n, _) => [a].any (·.1 == [n])) := hf ▸ .head _
    obtain ⟨hm, ha⟩ := List.mem_filter.1 hm
    have ha : a.1 = [m] := by simpa using ha
    refine ⟨by rintro rfl; rw [lookup_of_mem hnd hm] at hb0; exact hb0.symm, fun hne => ?_⟩
    rw [chosen_cons, ha, ite_eq_right (by simpa using hne)] at serve; exact serve.2 rfl
  have tested : ∀ {m b} {bs : List Check.Read.S} {p}, (n = m → b0 = b) → test ex go c (.eqs k m) b bs = some p →
      ∀ b' o', (n ≠ m → Does L N T c b' ρ o' bs ∧ DSs K ρ b' o') → (n = m → b' = b0 ∧ o' = o1) →
      ∃ r, (side W M cx hW).Run σ p.2 r ∧ Ok L T false c (sets b') (giving · b') ρ σ o' r := by
    intro m b bs p hbm ht b' o' h5 h6
    have hv := DEv.eqs (s := m) hk
    by_cases e : n = m
    · obtain ⟨rfl, rfl⟩ := h6 e
      have hbb := hbm e; subst hbb
      rw [decide_eq_true e] at hv
      exact (test_ok (b' := ([] : List JS)) (tt := true) hF hf hx hgo ht (by intro h; cases h) hs hv hD).2
    · obtain ⟨h7, h8⟩ := h5 e
      rw [decide_eq_false e] at hv
      simpa using (test_ok hF hf hx hgo ht (fun _ => h7) hs hv (by simpa using h8)).2
  generalize hfs : cs.filter (fun (n, _) => arms'.any (·.1 == [n])) = fs at h only
  cases arms' with
  | nil =>
    cases h
    obtain ⟨r, a, b⟩ : ∃ r, (side W M cx hW).Run σ dl r ∧ _ := serve.2 rfl σ hs
    obtain ⟨a', r, e, a, b⟩ := seq_ok (more := more) a b
    show ∃ r, (side W M cx hW).Run σ (sequence dl more) r ∧ _
    rw [e]; exact after a b
  | cons a as =>
    cases as with
    | cons a' as => exact several (Option.some.inj h).symm
    | nil =>
      cases fs with
      | nil => exact several (Option.some.inj h).symm
      | cons p fs =>
        obtain ⟨m, b⟩ := p
        dsimp only at h
        obtain ⟨h5, h10⟩ := only rfl rfl
        split at h
        · rename_i hlv
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hlv
          obtain ⟨p, h4, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨hlv, rfl⟩ := hlv
          by_cases e : n = m
          · obtain ⟨r, h6, h7⟩ := tested h5 h4 b0 o1 (fun h => absurd e h) fun _ => ⟨rfl, rfl⟩
            exact sub_ok (cr := c) hs hb hj ⟨r, h6, h7⟩ nofun (fun _ h => absurd h (no_next hD (h5 e ▸ hlv))) fun _ h => absurd h (no_next hD (h5 e ▸ hlv))
          · obtain ⟨r, h6, h7⟩ := tested h5 h4 [] (.next ρ) (fun _ => ⟨fun σ hs => right_nil (K := K) (last := false) σ _ hs .nil, .nil⟩) fun h => absurd h e
            cases h7 with | next h7 =>
            have hs2 := h7.at (c1 := c) hs rfl ⟨rfl, rfl, fun _ h => h, fun _ h => h, fun _ _ h => .inl h, fun f h => ⟨h, fun _ _ => nofun⟩, fun f h => ⟨h, fun _ _ => nofun⟩⟩
            obtain ⟨r, h8, h9⟩ := h10 e _ hs2
            have h9 := h9.back (c := c) (σ := σ) (S := sets b0) (G := (giving · b0)) ⟨⟨[], rfl⟩, fun _ _ _ => rfl, fun _ _ h => h, fun p t k y m ⟨x, a, b, _⟩ => ⟨m, h7.still p t k y m ⟨x, a, b, nofun⟩⟩, fun _ _ h => h,
              fun o => (h7.grew o).imp fun _ a => ⟨a.1, fun y hy => ⟨fun hk => (a.2 y hy).1 (hk.imp id fun ⟨p, t, k, m, x, a, b, _⟩ => ⟨p, t, k, m, x, a, b, nofun⟩), (a.2 y hy).2⟩⟩⟩ (fun _ _ h => h) fun _ _ h => .inr h
            obtain ⟨r, a, b⟩ := past_ok (last := last) (l := c.taken) (fun _ h => h) hs hb hj ⟨r, gives_app h6 h8, h9⟩ nofun fun _ _ => right_nil
            exact ⟨r, by simpa using a, b⟩
        · obtain ⟨p, h4, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨r, h6, h7⟩ := tested h5 h4 b0 o1 (fun e => ⟨h10 e, hD⟩) fun _ => ⟨rfl, rfl⟩
          exact after h6 h7
theorem swOn_ok (hF : Fit L N) (hf : ∀ l x, cx.free l x ∉ l) (hx : WriteOk L N K ex) (hgo : GoOk L N K T go) 
    {tagged : Bool} {cs : List (String × List JS)} {dd : List JS} (h : swOn ex go c last k e tagged cs dd rest = some ss) (hs : At L N c ρ σ)
    (hk : DEv K ρ k (.str n)) (hD : DSs K ρ ((cs.lookup n).getD dd) o1) (hj : Joins K ρ rest o1 o)
    (he : ∃ w, DEv K ρ e w ∧ ∀ v t d, Same W t w v → W.data t = some d → (∃ fl, v = .data (W.ctor d n) fl) ∧ n ∈ d.ctors.map (·.1) ∧ (tagged = true → Is d n w)) :
    ∃ r, (side W M cx hW).Run σ ss r ∧ Ok L T last c (sets (.switch k cs dd :: rest)) (giving · (.switch k cs dd :: rest)) ρ σ o r := by
  obtain ⟨w, he, hw⟩ := he
  obtain ⟨kt, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
  rw [at_data hs] at hd
  obtain ⟨⟨l, p, x⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ss, h2, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  obtain ⟨σ1, v, hs1, _, hx', hsv, _, back⟩ := wrote hx h1 hs he
  obtain ⟨hv, hn, hi⟩ := hw v kt d hsv hd
  obtain ⟨r, a, b⟩ := swBody_ok hF hf hx hgo h2 hs1 hx' hsv hv he hd hn hi hk hD hj
  exact back ⟨r, a, b.same rfl rfl (fun _ h => h) (fun _ _ => rfl) .refl⟩
/-- A variable that is given its value by statements of its own. -/
theorem decl_ok (hF : Fit L N) (hgo : GoOk L N K T go) {q} (h : how.decl go c last x y t b = some ss) (hx : c.has x ≠ true) (hN : N.lookup x = some (y, kt)) (hs : At L N c ρ σ) (hd : DSs K ρ (.decl x q :: b) o) :
    ∃ r, (side W M cx hW).Run σ ss r ∧ Ok L T last c (sets (.decl x q :: b)) (giving · (.decl x q :: b)) ρ σ o r := by
  unfold how at h; dsimp only at h
  split at h
  · rename_i a b
    split at h
    · rename_i hg
      obtain ⟨a', h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨more, h2, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      cases hd with
      | decl hd =>
        obtain ⟨r, a, b⟩ := new_ok (last := last) (t := t) (σ1 := (y, .unset) :: σ) (v := .unset) (c1 := { c.forget x with vars := (x, y, t) :: c.vars, unset := x :: c.unset }) hs hF (s := .decl x q) hN hx look_cons_eq
          (fun z hz => look_cons_ne hz) (fun _ => rfl) (by rfl) (by rfl) (by rfl) (fun _ h => h) (by rfl) (fun z hz => by simp [hz]) (fun h => by simp at h) (fun _ => by simp [giving1]) hd
          (more := sequence a' (mention y more)) fun σ1 o hs1 hd => by
            obtain ⟨b0, o1, hb, hD, hj⟩ := sub_inv (s := .block a) (by exact trivial) hd
            cases hb
            obtain ⟨r, g, k⟩ := hgo _ _ _ _ _ h1 _ _ hs1 hD
            obtain ⟨a', r, e, g, k⟩ := seq_ok (more := mention y more) g k
            rw [e]
            refine past_ok (la := false) (l := c.taken) (fun _ h => h) hs1 .block hj ⟨r, g, k⟩ nofun fun ρ' hn => ?_
            have h5 := hgo _ _ _ _ ρ' h2
            unfold mention; split; · exact h5
            intro σ o hs hd
            obtain ⟨r, h6, h7⟩ := h5 σ o hs hd
            obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (in_vnames.1 (show x ∈ ρ'.map (·.1) by rw [hn]; exact .head _))
            have hxv : List.lookup x ((x, y, t) :: c.vars) = some (y, t) := look_cons_eq
            obtain ⟨v, hy, hv⟩ := hs.vars x y t w hxv (past_unset (by exact hxv ▸ rfl) (.inr (by simpa only [giving1] using hg))) hw
            have hv : Same W t w v := hv
            exact ⟨r, stmts_cons (run_blank (ev_var hy hv.held) hv.held) h6, h7⟩
        exact ⟨r, stmts_cons run_empty a, b⟩
      | subRet h | subCont h | subNext h => cases h
    · cases h
  · cases h
theorem how_ok (hF : Fit L N) (hf : ∀ l x, cx.free l x ∉ l) : HowOk L N K T how where
  before := ⟨fun _ => rfl, nofun⟩
  given h _ := h
  ret h hv := gives_one (run_ret h hv.held)
  set := fun {σ y t x w v} h hv hb => by
    have hb := hb trivial
    show ∃ σ', Gives (stmts · M σ (if sameX x (.id y) then [] else [.set y x])) (.next σ') ∧ _
    split
    · rename_i e; have := sameX_eq e; subst this
      exact ⟨σ, gives_nil, id_value h hb, fun _ _ => rfl, fun _ => rfl⟩
    · exact ⟨Model.set σ y v, gives_one (run_set h hv.held hb), by rw [set_look, ite_eq_left rfl]; obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hb; rw [hu]; rfl,
        fun z hz => by rw [set_look, ite_eq_right hz], fun _ => set_names⟩
  first := fun {σ y t x w v more ss last c A G ρ o r} h hr hk hv hsv a b => by
    have hy : y ≠ "_" := by rintro rfl; exact hr (lits (by simp))
    unfold how at h; dsimp only at h
    split at h
    · cases h; exact ⟨r, stmts_cons (run_decl hv hsv.held hy) a, b⟩
    · split at h; · cases h
      rename_i hu hp; cases h
      obtain ⟨r, a, b⟩ := unused_ok (by simpa using hu) (by simpa using hp) a b
      exact ⟨r, stmts_cons (run_blank hv hsv.held) a, b⟩
  decl hgo h hx hN hs hd := decl_ok hF hgo h hx hN hs hd
  seq := fun h a b => by cases h; exact seq_ok a b
  within hx hgo h hq := assuming_ok hF hf hx hgo h hq
  test := fun {ex go c last q a a' b' l s ρ σ tt o} hx hgo h hi hb hs hq hd => by
    obtain rfl : last = false := by cases last; rfl; cases hi rfl
    obtain ⟨a, r, b, d⟩ := test_ok hF hf hx hgo h (fun e σ hs => by obtain ⟨r, a, b⟩ := hb e σ _ hs (by simpa [e] using hd); exact ⟨r, a, b⟩) hs hq hd
    exact ⟨a, r, b, d⟩
  switch := fun {ex go c last k cs d rest ss ρ σ o} hx hgo h hs hd => by
    obtain ⟨b0, o1, hb, hD, hj⟩ := sub_inv (s := .switch k cs d) trivial hd
    cases hb with | @switch _ _ n _ _ hk =>
    unfold how at h; dsimp only at h; split at h
    · refine swOn_ok hF hf hx hgo h hs hk hD hj ?_
      generalize hj : J.str n = j at hk
      cases hk with | mem he ho =>
      subst hj
      refine ⟨_, he, fun v t d hsv hd => ?_⟩
      obtain ⟨hpl, hu⟩ := tag_tagged hW.1 hsv hd rfl ho
      obtain ⟨k', fs, js, vs, h2, _, e', rfl, hi⟩ := is_union hW.1 hsv hd hpl hu
      cases e'; simp [List.lookup] at ho; subst ho
      exact ⟨⟨_, rfl⟩, List.mem_map_of_mem (f := (·.1)) (lookup_mem h2), fun _ => (hi _).2 rfl⟩
    · refine swOn_ok hF hf hx hgo h hs hk hD hj ⟨_, hk, fun v t d hsv hd => ⟨?_, ?_, nofun⟩⟩
      · generalize hj : J.str n = j at hsv
        cases hsv with
        | str => cases hd
        | enum hd' => rw [hd] at hd'; cases hd'; cases hj; exact ⟨_, rfl⟩
        | _ => cases hj
      · generalize hj : J.str n = j at hsv
        cases hsv with
        | str => cases hd
        | enum hd' _ _ h => rw [hd] at hd'; cases hd'; cases hj; exact h
        | _ => cases hj

end Leanto.Backend.Go.Stmts
