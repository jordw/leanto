import Leanto.Backend.Flow.BodyStmts
/-!
# `if` and `switch`, in any language

How a test is written is a language's own (`Splits`): some names the parts of a value that the test tells of. What the branches then do,
and what comes after them, is told here.
-/
namespace Leanto.Backend.Body
open Flow.Body (Lang Env Ctl Then)
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend.Tree
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.TypeScript (leaves)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {V β : Type}
variable {L : Side V β} {S S' : List String} {c c' c0 c1 : Cx β} {ρ ρ' ρ0 ρ1 : JEnv} {σ σ' σ0 σ1 γ γ' γ1 : Env V} {K : Calls} {T : Ty} {x : String}
  {Q Qi : Ctl V → Prop} {k : Rest L} {last la : Tail} {b : L.B} {ss rest : List JS} {o o' : Out} {r : Rec L} {go : Go L} {w : Splits β L.toCode}

variable [Verification.Lang] [JHost]
/-- What `yes` or `no` is asked, where the test came out so: it does what `Q` says wherever at least as much is known as in `c`. -/
def Does (L : Side V β) (c : Cx β) (ρ : JEnv) (σ : Env V) (b : Rest L) (Q : Ctl V → Prop) : Prop :=
  ∀ c1 b1 σ1 γ1, b c1 = some b1 → At L [] c ρ σ c1 ρ σ1 γ1 → c1.vars = c.vars → L.Free (Names γ1) b1 → L.Runs σ1 b1 Q
/-- `G`: what is asked of what writes the expressions. -/
structure SplitsOk (L : Side V β) (K : Calls) (G : Rec L → Prop) (w : Splits β L.toCode) : Prop where
  branch_normal : ∀ {r c q yes no bm b}, w.branch r c q yes no bm = some b → L.Normal bm → L.Normal b
  branch_free : ∀ {r c q yes no bm b D}, w.branch r c q yes no bm = some b → L.Free D b → L.Free D bm
  branch : ∀ {r c q yes no bm b ρ σ γ tt Q}, G r → w.branch r c q yes no bm = some b → L.Normal bm → (∀ c b, yes c = some b → L.Normal b) → (∀ c b, no c = some b → L.Normal b) → Ghost L c ρ σ γ → L.Free (Names γ) b →
    DEv K ρ q (.bool tt) → Does L c ρ σ (if tt then yes else no) (After σ (Then (bm = L.empty) L.unit (L.Runs · bm Q) Q)) → L.Runs σ b Q
  guard_normal : ∀ {r c q yes no b}, w.guard r c q yes no = some b → (∀ c b, no c = some b → L.Normal b) → L.Normal b
  guard : ∀ {r c q yes no b ρ σ γ tt Q}, G r → w.guard r c q yes no = some b → (∀ c b, yes c = some b → L.Normal b) → (∀ c b, no c = some b → L.Normal b) → Ghost L c ρ σ γ → L.Free (Names γ) b →
    DEv K ρ q (.bool tt) → (tt = true → Does L c ρ σ yes fun r => (∀ v σ1, r ≠ .val v σ1) ∧ After σ Q r) → (tt = false → Does L c ρ σ no Q) → L.Runs σ b Q
  cases_normal : ∀ {r c la key cs no bm b}, w.cases r c la key cs no bm = some b → (∀ c b, no c = some b → L.Normal b) → L.Normal bm → L.Normal b
  cases_free : ∀ {r c la key cs no bm b D}, w.cases r c la key cs no bm = some b → L.Free D b → L.Free D bm
  cases : ∀ {r c la key cs no bm b ρ σ γ s Q}, G r → w.cases r c la key cs no bm = some b → (cs.map (·.1)).Nodup → L.Normal bm → (∀ p ∈ cs, ∀ c b, p.2 c = some b → L.Normal b) →
    (∀ c b, no c = some b → L.Normal b) → Ghost L c ρ σ γ → L.Free (Names γ) b → DEv K ρ key (.str s) →
    Does L c ρ σ ((cs.lookup s).getD no) (After σ (Then (bm = L.empty) L.unit (L.Runs · bm Q) Q)) → L.Runs σ b Q

/-- More is known, and the variables are as they were. -/
theorem At.into (hA : At L S c0 ρ0 σ0 c ρ σ γ) (h : At L [] c ρ σ c1 ρ σ1 γ1) : At L S c0 ρ0 σ0 c1 ρ σ1 γ1 := by
  have same : ∀ y ∈ c.taken, σ1.lookup y = σ.lookup y := fun y hy => h.since.same' y hy nofun
  obtain ⟨E0, e0, f0⟩ := hA.since.ext'
  obtain ⟨E1, e1, f1⟩ := h.since.ext'
  refine ⟨h.ghost, ⟨hA.since.ext, hA.since.once, hA.since.same, ⟨E1 ++ E0, by rw [e1, e0, List.append_assoc], fun y hy => ?_⟩, fun y hy hn => ?_, fun x y t w' a b d => ?_, h.since.clear⟩, hA.under.trans h.under, hA.used⟩
  · exact (List.mem_append.1 hy).elim (fun h h' => f1 y h (hA.under.taken y h')) (f0 y)
  · rw [same y (hA.under.taken y hy)]; exact hA.since.same' y hy hn
  · obtain ⟨v, e, s⟩ := hA.since.vals x y t w' a b d
    exact ⟨v, by rw [same y (hA.under.taken y (hA.used x y t a))]; exact e, s⟩
theorem Ends.more (E : Ends L T S c0 ρ0 σ0 c last ss k Q o) (hu : Under c c') (hv : c'.vars = c.vars) : Ends L T S c0 ρ0 σ0 c' last ss k Q o := by
  cases o with
  | ret | cont => exact E
  | next ρ1 => exact ⟨fun c1 b1 σ1 γ1 h1 hA hf he => E.1 c1 b1 σ1 γ1 h1 hA hf ⟨hu.trans he.under, fun z hz h => he.gave z hz (by rw [hv]; exact h), he.still⟩, E.2⟩
/-- What is asked of a scope that leaves, after which nothing comes. -/
theorem leave_ends {s : JS} {rest : List JS} {bd ci} (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hS : ∀ x ∈ sets1 s, x ∈ S)
    (hs : Seq K ρ rest (Verification.pop ρ) o o') (hn : ∀ ρ', o' ≠ .next ρ') (E : Ends L T S c0 ρ0 σ0 c last (s :: rest) k Q o)
    (q1 : ∀ v, Q (.ret v) → Qi (.ret v)) (q2 : ∀ σ1, After σ Q (.cont σ1) → Qi (.cont σ1)) :
    Ends L T (sets1 s) c ρ σ ci .more bd done Qi o' := by
  cases o' with
  | ret w => cases hs; exact fun v hv => ⟨q1 v (E v hv).1, nofun⟩
  | cont ρ' => cases hs; exact fun σ1 h1 => ⟨q2 σ1 fun σ2 h2 => (E _ (hA.since.scope hA.under hA.used hS h1 h2)).1, nofun⟩
  | next ρ' => exact absurd rfl (hn ρ')
theorem Ends.wait {bd} (E : Ends L T S c0 ρ0 σ0 c last bd done Q o) (b : Bool) : Ends L T S c0 ρ0 σ0 c (last.wait b) bd done Q o := by
  unfold Tail.wait; split
  · rename_i h; obtain ⟨_, rfl⟩ := h
    cases o with
    | ret w => exact fun v hv => ⟨(E v hv).1, nofun⟩
    | cont ρ' => exact fun σ1 h1 => ⟨(E σ1 h1).1, nofun⟩
    | next ρ1 => exact ⟨fun c1 b1 σ1 γ1 h1 hA hf he => E.1 c1 b1 σ1 γ1 h1 hA hf ⟨he.under, he.gave, nofun⟩, nofun⟩
  · exact E

theorem stIf_normal {G : Rec L → Prop} (hw : SplitsOk L K G w) (hG : GoOk L K T go) (hk : ∀ c b, k c = some b → L.Normal b) {q a bb} (h : stIf w r go c last q a bb rest k = some b) : L.Normal b := by
  unfold stIf at h; dsimp only at h; split at h
  · exact hw.guard_normal h fun _ _ h => hG.normal hk h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, hm, h⟩ := h; exact hw.branch_normal h (hG.normal hk hm)
theorem stIf_ok {G : Rec L → Prop} (hw : SplitsOk L K G w) (hr : G r) (hG : GoOk L K T go) (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more → k = done) {q a bb tt}
    (hS : ∀ x ∈ sets (.ifS q a bb :: rest), x ∈ S) (hkn : ∀ c b, k c = some b → L.Normal b) (h : stIf w r go c last q a bb rest k = some b) (hf : L.Free (Names γ) b)
    (hq : DEv K ρ q (.bool tt)) (hd : DSs K ρ (if tt then a else bb) o') (hs : Seq K ρ rest (Verification.pop ρ) o o') (E : Ends L T S c0 ρ0 σ0 c last (.ifS q a bb :: rest) k Q o) :
    L.Runs σ b Q := by
  have hS1 : ∀ x ∈ sets1 (.ifS q a bb), x ∈ S := fun x hx => hS x (by rw [sets]; exact List.mem_append_left _ hx)
  have hS2 : ∀ x ∈ sets rest, x ∈ S := fun x hx => hS x (by rw [sets]; exact List.mem_append_right _ hx)
  have start := At.start (S := sets1 (.ifS q a bb)) hA.ghost
  unfold stIf at h; dsimp only at h; split at h
  · rename_i al; simp only [Bool.and_eq_true, List.isEmpty_iff] at al
    refine hw.guard hr h (fun _ _ h => hG.normal done_normal h) (fun _ _ h => hG.normal hkn h) hA.ghost hf hq (fun ht => ?_) fun ht => ?_ <;> subst ht <;> intro c1 b1 σ1 γ1 h1 hA1 hv f1
    · exact hG.does (start.into hA1) (fun _ => rfl) if_sets.1 done_normal h1 f1 hd
        (leave_ends hA hS1 hs (fun _ => no_next hd al.1) E (fun _ h => ⟨nofun, h⟩) fun _ h => ⟨nofun, h⟩)
    · obtain ⟨_, rfl⟩ := al
      cases hd
      refine hG.does (hA.into hA1) hk hS2 hkn h1 f1 (by simpa [Seq, Verification.pop] using hs) (E.rest hA1.under ?_ ?_) <;> intros <;> simp_all [giving1, giving]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨bm, hm, h⟩ := h
    have hb := hG.normal hkn hm
    refine hw.branch hr h hb (fun _ _ h => hG.normal done_normal h) (fun _ _ h => hG.normal done_normal h) hA.ghost hf hq fun c1 b1 σ1 γ1 h1 hA1 hv f1 => ?_
    have E' := scope_ends (ci := c) (bd := if tt then a else bb) hG hA hk hS hkn hm (hw.branch_free h hf) (fun _ => if_gives) .refl rfl hs E
    cases tt
    · exact hG.does (start.into hA1) (fun _ => rfl) if_sets.2 done_normal h1 f1 hd (E'.more hA1.under hv)
    · exact hG.does (start.into hA1) (fun _ => rfl) if_sets.1 done_normal h1 f1 hd ((E'.wait _).more hA1.under hv)

theorem lookup_bodies {α γ} {F : α → γ} {s : String} {d : α} : ∀ {cs : List (String × α)}, ((cs.map fun p => (p.1, F p.2)).lookup s).getD (F d) = F ((cs.lookup s).getD d)
  | [] => rfl
  | (n, a) :: cs => by
    by_cases h : s = n
    · subst h; simp
    · simp only [List.map_cons, look_cons_ne h]; exact lookup_bodies
theorem stSwitch_normal {G : Rec L → Prop} (hw : SplitsOk L K G w) (hG : GoOk L K T go) (hk : ∀ c b, k c = some b → L.Normal b) {key cs d} (h : stSwitch w r go c last key cs d rest k = some b) : L.Normal b := by
  unfold stSwitch at h; dsimp only at h; split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, hm, h⟩ := h; exact hw.cases_normal h (fun _ _ h => hG.normal done_normal h) (hG.normal hk hm)
  · cases h
theorem stSwitch_ok {G : Rec L → Prop} (hw : SplitsOk L K G w) (hr : G r) (hG : GoOk L K T go) (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more → k = done) {key cs d s}
    (hS : ∀ x ∈ sets (.switch key cs d :: rest), x ∈ S) (hkn : ∀ c b, k c = some b → L.Normal b) (h : stSwitch w r go c last key cs d rest k = some b) (hf : L.Free (Names γ) b)
    (hq : DEv K ρ key (.str s)) (hd : DSs K ρ ((cs.lookup s).getD d) o') (hs : Seq K ρ rest (Verification.pop ρ) o o') (E : Ends L T S c0 ρ0 σ0 c last (.switch key cs d :: rest) k Q o) :
    L.Runs σ b Q := by
  have sel : DSel K ρ (.switch key cs d) ((cs.lookup s).getD d) := .switch hq
  unfold stSwitch at h; dsimp only at h; split at h
  · rename_i hn
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨bm, hm, h⟩ := h
    have E' := scope_ends (ci := c) hG hA hk hS hkn hm (hw.cases_free h hf) (fun _ => dsel_giving sel) .refl rfl hs E
    refine hw.cases hr h (by simpa [List.map_map, Function.comp_def] using hn) (hG.normal hkn hm) (fun p hp _ _ h => ?_) (fun _ _ h => hG.normal done_normal h) hA.ghost hf hq
      fun c1 b1 σ1 γ1 h1 hA1 hv f1 => ?_
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; exact hG.normal done_normal h
    · rw [lookup_bodies (F := fun a c => go c (last.no !rest.isEmpty) a done)] at h1
      exact hG.does ((At.start (S := sets1 (.switch key cs d)) hA.ghost).into hA1) (fun _ => rfl) (dsel_sets sel) done_normal h1 f1 hd (E'.more hA1.under hv)
  · cases h

theorem branches_ok {G : Rec L → Prop} (hw : SplitsOk L K G w) {ex : Nat → Rec L} (hr : ∀ n, G (ex n)) {more : Nat → Go L → Go L} (hM : ∀ n go, GoOk L K T go → GoOk L K T (more n go))
    (n : Nat) (go : Go L) (hG : GoOk L K T go) : GoOk L K T (branches w ex more n go) where
  nil h := (hM n go hG).nil h
  normal hk h := by
    unfold branches at h; split at h
    · exact stIf_normal hw hG hk h
    · exact stSwitch_normal hw hG hk h
    · exact (hM n go hG).normal hk h
  does hA hk hS hkn h hf hd E := by
    unfold branches at h; split at h
    · obtain ⟨bd, o', sel, d1, d2⟩ := sel_ok rfl hd
      cases sel with | ifS hq => exact stIf_ok hw (hr n) hG hA hk hS hkn h hf hq d1 d2 E
    · obtain ⟨bd, o', sel, d1, d2⟩ := sel_ok rfl hd
      cases sel with | switch hq => exact stSwitch_ok hw (hr n) hG hA hk hS hkn h hf hq d1 d2 E
    · exact (hM n go hG).does hA hk hS hkn h hf hd E

/-- What `before` gives does what the statements do that it was given. -/
structure BeforeOk (L : Side V β) (K : Calls) (before : Cx β → List JS → Option (List JS)) : Prop where
  nil : ∀ c, before c [] = none
  sets : ∀ {c ss ss'}, before c ss = some ss' → sets ss' = sets ss
  does : ∀ {T S c0 ρ0 σ0 c ρ σ γ last k Q o ss ss'}, before c ss = some ss' → At L S c0 ρ0 σ0 c ρ σ γ → DSs K ρ ss o → Ends L T S c0 ρ0 σ0 c last ss k Q o →
    ∃ o', DSs K ρ ss' o' ∧ Ends L T S c0 ρ0 σ0 c last ss' k Q o'
theorem parting_ok {before : Cx β → List JS → Option (List JS)} (hb : BeforeOk L K before) {more : Nat → Go L → Go L} (hM : ∀ n go, GoOk L K T go → GoOk L K T (more n go)) (n : Nat) (go : Go L) (hG : GoOk L K T go) :
    GoOk L K T (parting before more n go) := by
  refine ⟨fun h => ?_, fun hk h => ?_, fun hA hk hS hkn h hf hd E => ?_⟩ <;> unfold parting at h
  · rw [hb.nil] at h; exact (hM n go hG).nil h
  · split at h
    · exact hG.normal hk h
    · exact (hM n go hG).normal hk h
  · split at h
    · rename_i hs
      obtain ⟨o', a, b⟩ := hb.does hs hA hd E
      exact hG.does hA hk (by rw [hb.sets hs]; exact hS) hkn h hf a b
    · exact (hM n go hG).does hA hk hS hkn h hf hd E
end Leanto.Backend.Body
