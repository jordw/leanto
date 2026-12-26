import Leanto.Backend.Flow.BodyStmts
import Leanto.Backend.Flow.Learn
/-!
# `if` and `switch`, in any language

How a test is written is a language's own (`Splits`): some names the parts of a value that the test tells of. What the branches then do,
and what comes after them, is told here.
-/
namespace Leanto.Backend.Body
open Flow.Body (Lang Env Ctl Then After)
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend.Tree
open Leanto.Backend.TypeScript (leaves)
open Leanto.Backend.Go (Data Kind)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {V β : Type}
variable {L : Side V β} {S S' : List String} {c c' c0 c1 : Cx β} {ρ ρ' ρ0 ρ1 : JEnv} {σ σ' σ0 σ1 γ γ' γ1 : Env V} {K : Calls} {T : Ty} {x : String}
  {Q Qi : Ctl V → Prop} {k : Rest L} {last la : Tail} {b : L.B} {ss rest : List JS} {o o' : Out} {r : Rec L} {go : Go L} {w : Splits β L.toCode} {ws : Nat → Splits β L.toCode}

variable [Verification.Lang] [JHost]
/-- What `yes` or `no` is asked, where the test came out so: it does what `Q` says wherever at least as much is known as in `c`. -/
def Does (L : Side V β) (c : Cx β) (ρ : JEnv) (σ : Env V) (b : Rest L) (Q : Ctl V → Prop) : Prop :=
  ∀ c1 b1 σ1 γ1, b c1 = some b1 → At L [] c ρ σ c1 ρ σ1 γ1 → c1.vars = c.vars → L.Free (Names γ1) b1 → L.Runs σ1 b1 Q
/-- `G`: what is asked of what writes the expressions. -/
structure SplitsOk (L : Side V β) (K : Calls) (G : Rec L → Prop) (w : Splits β L.toCode) : Prop where
  branch_normal : ∀ {r c q yes no rest b}, w.branch r c q yes no rest = some b → (∀ ns bm, rest ns = some bm → L.Normal bm) → L.Normal b
  branch : ∀ {r c q yes no rest b ρ σ γ tt Q}, G r → w.branch r c q yes no rest = some b → (∀ ns bm, rest ns = some bm → L.Normal bm) → (∀ c b, yes c = some b → L.Normal b) → (∀ c b, no c = some b → L.Normal b) → Ghost L c ρ σ γ → L.Free (Names γ) b →
    DEv K ρ q (.bool tt) → (∀ ns bm, rest ns = some bm → L.Free (Names γ) bm → Does L c ρ σ (if tt then yes else no) (After σ (Then (bm = L.empty) L.unit (L.Runs · bm Q) Q))) → L.Runs σ b Q
  guard_normal : ∀ {r c q yes no b}, w.guard r c q yes no = some b → (∀ c b, no c = some b → L.Normal b) → L.Normal b
  guard : ∀ {r c q yes no b ρ σ γ tt Q}, G r → w.guard r c q yes no = some b → (∀ c b, yes c = some b → L.Normal b) → (∀ c b, no c = some b → L.Normal b) → Ghost L c ρ σ γ → L.Free (Names γ) b →
    DEv K ρ q (.bool tt) → (tt = true → Does L c ρ σ yes fun r => (∀ v σ1, r ≠ .val v σ1) ∧ After σ Q r) → (tt = false → Does L c ρ σ no Q) → L.Runs σ b Q
  cases_normal : ∀ {last lv ld r c la key cs no rest b}, w.cases last lv ld r c la key cs no rest = some b → (∀ c b, no c = some b → L.Normal b) → (∀ ns bm, rest ns = some bm → L.Normal bm) → L.Normal b
  /-- (Where `lv` says so, the chosen body leaves; where `last` does, nothing comes after.) -/
  cases : ∀ {last lv ld r c la key cs no rest b ρ σ γ s Q}, G r → w.cases last lv ld r c la key cs no rest = some b → (cs.map (·.1)).Nodup → (∀ ns bm, rest ns = some bm → L.Normal bm) → (last = true → ∀ ns bm, rest ns = some bm → bm = L.empty) → (cs.lookup s = none → lv s = ld) → (∀ p ∈ cs, ∀ c b, p.2 c = some b → L.Normal b) →
    (∀ c b, no c = some b → L.Normal b) → Ghost L c ρ σ γ → L.Free (Names γ) b → DEv K ρ key (.str s) →
    (lv s = false → ∀ ns bm, rest ns = some bm → L.Free (Names γ) bm → Does L c ρ σ ((cs.lookup s).getD no) (After σ (Then (bm = L.empty) L.unit (L.Runs · bm Q) Q))) →
    (lv s = true → Does L c ρ σ ((cs.lookup s).getD no) fun r => (∀ v σ1, r ≠ .val v σ1) ∧ After σ Q r) → L.Runs σ b Q

/-- What leaves does whatever comes after it. -/
theorem Does.then {b : Rest L} {bm : L.B} (h : Does L c ρ σ b fun r => (∀ v σ1, r ≠ .val v σ1) ∧ After σ Q r) : Does L c ρ σ b (After σ (Then (bm = L.empty) L.unit (L.Runs · bm Q) Q)) :=
  fun c1 b1 σ1 γ1 h1 hA hv f1 => L.run_mono (fun r h => by
    cases r with
    | val v σ1 => exact absurd rfl (h.1 v σ1)
    | ret | cont => exact h.2) (h c1 b1 σ1 γ1 h1 hA hv f1)

/-- What is asked of a language that gets the rest as it is written. -/
structure ToldOk (L : Side V β) (K : Calls) (G : Rec L → Prop) (wb : Rec L → Cx β → JE → Rest L → Rest L → L.B → Option L.B) (wg : Rec L → Cx β → JE → Rest L → Rest L → Option L.B)
    (wc : Rec L → Cx β → Tail → JE → List (String × Rest L) → Rest L → L.B → Option L.B) : Prop where
  branch_normal : ∀ {r c q yes no bm b}, wb r c q yes no bm = some b → L.Normal bm → L.Normal b
  branch_free : ∀ {r c q yes no bm b D}, wb r c q yes no bm = some b → L.Free D b → L.Free D bm
  branch : ∀ {r c q yes no bm b ρ σ γ tt Q}, G r → wb r c q yes no bm = some b → L.Normal bm → (∀ c b, yes c = some b → L.Normal b) → (∀ c b, no c = some b → L.Normal b) → Ghost L c ρ σ γ → L.Free (Names γ) b →
    DEv K ρ q (.bool tt) → Does L c ρ σ (if tt then yes else no) (After σ (Then (bm = L.empty) L.unit (L.Runs · bm Q) Q)) → L.Runs σ b Q
  guard_normal : ∀ {r c q yes no b}, wg r c q yes no = some b → (∀ c b, no c = some b → L.Normal b) → L.Normal b
  guard : ∀ {r c q yes no b ρ σ γ tt Q}, G r → wg r c q yes no = some b → (∀ c b, yes c = some b → L.Normal b) → (∀ c b, no c = some b → L.Normal b) → Ghost L c ρ σ γ → L.Free (Names γ) b →
    DEv K ρ q (.bool tt) → (tt = true → Does L c ρ σ yes fun r => (∀ v σ1, r ≠ .val v σ1) ∧ After σ Q r) → (tt = false → Does L c ρ σ no Q) → L.Runs σ b Q
  cases_normal : ∀ {r c la key cs no bm b}, wc r c la key cs no bm = some b → (∀ c b, no c = some b → L.Normal b) → L.Normal bm → L.Normal b
  cases_free : ∀ {r c la key cs no bm b D}, wc r c la key cs no bm = some b → L.Free D b → L.Free D bm
  cases : ∀ {r c la key cs no bm b ρ σ γ s Q}, G r → wc r c la key cs no bm = some b → (cs.map (·.1)).Nodup → L.Normal bm → (∀ p ∈ cs, ∀ c b, p.2 c = some b → L.Normal b) →
    (∀ c b, no c = some b → L.Normal b) → Ghost L c ρ σ γ → L.Free (Names γ) b → DEv K ρ key (.str s) →
    Does L c ρ σ ((cs.lookup s).getD no) (After σ (Then (bm = L.empty) L.unit (L.Runs · bm Q) Q)) → L.Runs σ b Q
theorem ToldOk.ok {G : Rec L → Prop} {wb wg wc} (H : ToldOk L K G wb wg wc) : SplitsOk L K G (.told wb wg wc) where
  branch_normal h hb := by obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.1 h; exact H.branch_normal h (hb _ _ hm)
  branch hr h hb ny nn hg hf hq hD := by obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.1 h; exact H.branch hr h (hb _ _ hm) ny nn hg hf hq (hD _ _ hm (H.branch_free h hf))
  guard_normal := H.guard_normal
  guard := H.guard
  cases_normal h hn hb := by obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.1 h; exact H.cases_normal h hn (hb _ _ hm)
  cases {last lv ld r c la key cs no rest b ρ σ γ s Q} hr h hn hb _ _ hy hd hg hf hq hD hD' := by
    obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.1 h
    refine H.cases hr h hn (hb _ _ hm) hy hd hg hf hq ?_
    cases ho : lv s with
    | false => exact hD ho _ _ hm (H.cases_free h hf)
    | true => exact (hD' ho).then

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
/-- What a test tells is so, where the values of a type are as `Knows` asks. -/
theorem Ghost.learn (hK : Kinds L.cx.data fun t w => ∃ v, L.Same t w v) (hd : c.data = L.cx.data) (h : Ghost L c ρ σ γ) {q b} (hq : DEv K ρ q (.bool b)) : At L [] c ρ σ (c.learn b q) ρ σ γ := by
  obtain ⟨a, a', e⟩ := learn_rest (e := q) (c := c) (b := b)
  have hs := h.state
  obtain ⟨hf, _, g⟩ := Flow.learn_named (e := q) (c := c) (b := b)
  have kn := Flow.learn_knows (hd ▸ hK) ⟨fun p t k ns m w d x y ⟨v, z⟩ => hs.facts p t k ns m w v d x (hd ▸ y) z, fun p t k m w d x y ⟨v, z⟩ => hs.nots p t k m w v d x (hd ▸ y) z⟩ hq
  have hd' : (c.learn b q).data = L.cx.data := (funext fun t => by rw [← Flow.data_fixed, hf, Flow.data_fixed]).trans hd
  refine ⟨⟨{ hs with
    w := L.of hf hs.w, free := ?_, keeps := by rw [a']; exact hs.keeps, bound := by rw [a]; exact hs.bound, used := by rw [a, a']; exact hs.used
    only := by unfold Cx.has; rw [a, e]; exact hs.only, apart := by rw [a]; exact hs.apart, vars := by rw [a, e]; exact hs.vars
    facts := fun p t k ns m w v d x y z => kn.facts p t k ns m w d x (hd' ▸ y) ⟨v, z⟩
    named := fun p t k ns m => hs.named p t k ns (g _ _ _ _ m), still := fun p t k ns m => by rw [a, a']; exact hs.still p t k ns (g _ _ _ _ m)
    nots := fun p t k m w v d x y z => kn.nots p t k m w d x (hd' ▸ y) ⟨v, z⟩ }, by rw [a, a']; exact h.clear⟩, .refl h,
    ⟨fun _ _ h => by rw [a]; exact h, fun _ h => by rw [a']; exact h, fun _ _ h => by rw [← e]; exact h, fun _ _ _ h h' => by rw [a, h'] at h; cases h⟩, hs.used⟩
  exact (congrArg (·.free) hf).trans rfl ▸ hs.free
theorem Ghost.learns (hK : Kinds L.cx.data fun t w => ∃ v, L.Same t w v) : ∀ {qs : List (Bool × JE)} {c : Cx β}, c.data = L.cx.data → Ghost L c ρ σ γ → (∀ p ∈ qs, DEv K ρ p.2 (.bool p.1)) →
    At L [] c ρ σ (qs.foldl (fun c (v, q) => c.learn v q) c) ρ σ γ ∧ (qs.foldl (fun c (v, q) => c.learn v q) c).vars = c.vars
  | [], _, _, h, _ => ⟨.start h, rfl⟩
  | (v, q) :: _, c, hd, h, hq =>
    have h1 := h.learn hK hd (hq _ (.head _))
    have hd' : (c.learn v q).data = L.cx.data := (funext fun t => by rw [← Flow.data_fixed, Flow.learn_named.1, Flow.data_fixed]).trans hd
    let ⟨h2, e⟩ := Ghost.learns hK hd' h1.ghost fun p hp => hq p (.tail _ hp)
    ⟨h1.into h2, e.trans learn_rest.1⟩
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
  · exact hw.branch_normal h fun _ _ hm => hG.normal hk hm
theorem stIf_ok {G : Rec L → Prop} (hw : SplitsOk L K G w) (hr : G r) (hG : GoOk L K T go) (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more ∨ L.tail = false → k = done) {q a bb tt}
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
  · refine hw.branch hr h (fun _ _ hm => hG.normal hkn hm) (fun _ _ h => hG.normal done_normal h) (fun _ _ h => hG.normal done_normal h) hA.ghost hf hq fun ns bm hm f2 c1 b1 σ1 γ1 h1 hA1 hv f1 => ?_
    have E' := scope_ends (ci := c) (bd := if tt then a else bb) hG hA hk hS hkn ns hm f2 (fun _ => if_gives) .refl rfl hs E
    cases tt
    · exact hG.does (start.into hA1) (fun _ => rfl) if_sets.2 done_normal h1 f1 hd (E'.more hA1.under hv)
    · exact hG.does (start.into hA1) (fun _ => rfl) if_sets.1 done_normal h1 f1 hd ((E'.wait _).more hA1.under hv)

theorem lookup_bodies {α γ} {F : String → α → γ} {s : String} {d : γ} : ∀ {cs : List (String × α)}, ((cs.map fun p => (p.1, F p.1 p.2)).lookup s).getD d = match cs.lookup s with | some a => F s a | none => d
  | [] => rfl
  | (n, a) :: cs => by
    by_cases h : s = n
    · subst h; simp
    · simp only [List.map_cons, look_cons_ne h]; exact lookup_bodies
theorem stSwitch_normal {G : Rec L → Prop} (hw : SplitsOk L K G w) (hG : GoOk L K T go) (hk : ∀ c b, k c = some b → L.Normal b) {key cs d} (h : stSwitch w r go c last key cs d rest k = some b) : L.Normal b := by
  unfold stSwitch at h; dsimp only at h; split at h
  · exact hw.cases_normal h (fun _ _ h => hG.normal done_normal h) fun _ _ hm => hG.normal hk hm
  · cases h
theorem stSwitch_ok {G : Rec L → Prop} (hw : SplitsOk L K G w) (hr : G r) (hG : GoOk L K T go) (hA : At L S c0 ρ0 σ0 c ρ σ γ) (hk : last ≠ .more ∨ L.tail = false → k = done) {key cs d s}
    (hS : ∀ x ∈ sets (.switch key cs d :: rest), x ∈ S) (hkn : ∀ c b, k c = some b → L.Normal b) (h : stSwitch w r go c last key cs d rest k = some b) (hf : L.Free (Names γ) b)
    (hq : DEv K ρ key (.str s)) (hd : DSs K ρ ((cs.lookup s).getD d) o') (hs : Seq K ρ rest (Verification.pop ρ) o o') (E : Ends L T S c0 ρ0 σ0 c last (.switch key cs d :: rest) k Q o) :
    L.Runs σ b Q := by
  have sel : DSel K ρ (.switch key cs d) ((cs.lookup s).getD d) := .switch hq
  -- the body that is written for `s`
  have body : ∀ {v c1 b1}, (((cs.map fun p => (p.1, fun c => go c ((L.within last rest).no (!L.inner && !L.tail && leaves ((cs.lookup p.1).getD d))) p.2 done)).lookup s).getD
        fun c => go c ((L.within last rest).no (!L.inner && !L.tail && leaves d)) d done) c1 = some b1 →
      (!L.inner && !L.tail && leaves ((cs.lookup s).getD d)) = v → go c1 ((L.within last rest).no v) ((cs.lookup s).getD d) done = some b1 := by
    intro v c1 b1 h1 ho
    rw [lookup_bodies (F := fun n a c => go c ((L.within last rest).no (!L.inner && !L.tail && leaves ((cs.lookup n).getD d))) a done)] at h1
    subst ho
    cases hc : cs.lookup s with
    | none => rw [hc] at h1; exact h1
    | some a => rw [hc] at h1; exact h1
  unfold stSwitch at h; dsimp only at h; split at h
  · rename_i hn
    refine hw.cases hr h (by simpa [List.map_map, Function.comp_def] using hn) (fun _ _ hm => hG.normal hkn hm) (fun ho ns bm hm => ?_) (fun hno => ?_) (fun p hp _ _ h => ?_) (fun _ _ h => hG.normal done_normal h) hA.ghost hf hq
      (fun ho ns bm hm f2 c1 b1 σ1 γ1 h1 hA1 hv f1 => ?_) fun ho c1 b1 σ1 γ1 h1 hA1 hv f1 => ?_
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at ho
      obtain ⟨ht, rfl⟩ := ho
      have := hG.nil hm; rw [hk (.inr ht)] at this; cases this; rfl
    · cases hc : cs.lookup s with
      | none => rfl
      | some a =>
        rw [List.lookup_eq_none_iff] at hno
        simpa using hno _ (List.mem_map_of_mem (f := fun p : String × List JS => (p.1, fun c => go c ((L.within last rest).no _) p.2 done)) (lookup_mem hc))
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; exact hG.normal done_normal h
    · have E' := scope_ends (ci := c) hG hA hk hS hkn ns hm f2 (fun _ => dsel_giving sel) .refl rfl hs E
      have E' := E'.more hA1.under hv
      exact hG.does ((At.start (S := sets1 (.switch key cs d)) hA.ghost).into hA1) (fun _ => rfl) (dsel_sets sel) done_normal (body h1 ho) f1 hd E'
    · have hl : leaves ((cs.lookup s).getD d) = true := by simpa using (Bool.and_eq_true .. ▸ ho).2
      exact hG.does ((At.start (S := sets1 (.switch key cs d)) hA.ghost).into hA1) (fun _ => rfl) (dsel_sets sel) done_normal (body h1 ho) f1 hd
        (leave_ends hA (fun x hx => hS x (by rw [sets]; exact List.mem_append_left _ hx)) hs (fun _ => no_next hd hl) E (fun _ h => ⟨nofun, h⟩) fun _ h => ⟨nofun, h⟩)
  · cases h

theorem branches_ok {G : Rec L → Prop} (hw : ∀ n, SplitsOk L K G (ws n)) {ex : Nat → Rec L} (hr : ∀ n, G (ex n)) {more : Nat → Go L → Go L} (hM : ∀ n go, GoOk L K T go → GoOk L K T (more n go))
    (n : Nat) (go : Go L) (hG : GoOk L K T go) : GoOk L K T (branches ws ex more n go) where
  nil h := (hM n go hG).nil h
  normal hk h := by
    unfold branches at h; split at h
    · exact stIf_normal (hw n) hG hk h
    · exact stSwitch_normal (hw n) hG hk h
    · exact (hM n go hG).normal hk h
  does hA hk hS hkn h hf hd E := by
    unfold branches at h; split at h
    · obtain ⟨bd, o', sel, d1, d2⟩ := sel_ok rfl hd
      cases sel with | ifS hq => exact stIf_ok (hw n) (hr n) hG hA hk hS hkn h hf hq d1 d2 E
    · obtain ⟨bd, o', sel, d1, d2⟩ := sel_ok rfl hd
      cases sel with | switch hq => exact stSwitch_ok (hw n) (hr n) hG hA hk hS hkn h hf hq d1 d2 E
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
