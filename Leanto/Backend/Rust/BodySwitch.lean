import Leanto.Backend.Rust.BodyIf
import Leanto.Backend.Rust.RustSwitchProof
/-!
# `match` in Rust, for the general proof of statements
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Read (RE St B Pat blockLike)
open Model
attribute [local instance] rustLang

variable [JHost] {W : W} {K : Calls} {M : Module} {cx c c' : Cx} {ρ : JEnv} {σ γ : Model.Env} {t : Ty} {v : Val} {s : String} {r : Rec} {data : Data} {value : Option JE}
  {x : RE} {Q Qi : Ctl → Prop} {bd d : Cx → Option B} {cs : List (String × (Cx → Option B))}
def Does' (W : Tree.W) (M : Module) (c : Cx) (ρ : JEnv) (σ : Model.Env) (b : Cx → Option B) (Q : Ctl → Prop) : Prop :=
  ∀ c1 b1 σ1 γ1, b c1 = some b1 → At W [] c ρ σ c1 ρ σ1 γ1 → c1.vars = c.vars → Free (names γ1) (usesB · b1) → Runs M σ1 b1 Q
theorem assumed_ok (hr : Good W K M r) (hg : Ghost W c ρ σ γ) (hn : ∀ c b, d c = some b → Normal b) {qs b} (hq : Gave K ρ qs) (hD : Does' W M c ρ σ d Qi)
    (h : assumed r c qs d = some b) (hf : Free (names γ) (usesB · b)) : Runs M σ b Qi := by
  obtain ⟨hA, h1, _, _⟩ := (At.start (S := []) hg).learns hq
  refine settle_ok hr hn (c2 := learnAll c qs) hg.state.data (fun c1 b1 σ1 γ1 hb hA1 hf1 _ hv _ => hD c1 b1 σ1 γ1 hb hA1 (hv.trans h1) hf1) hA .refl rfl rfl (fun e he => ?_) h hf
  obtain ⟨p, hp, he⟩ := List.mem_flatMap.1 he
  exact told_ok hg.state (hq p hp) e he
theorem case_arm_ok (hA : Ghost W c ρ σ γ) (hC : Case W K c ρ data value v s) (hb : Does' W M c ρ σ bd Qi) {n body arm} (hn : n ∈ data.ctors.map (·.1))
    (hbd : n = s → body = bd) (h : caseArm c data value n body = some arm) :
    arm.1 = n ∧ Good' M σ v Qi (names γ) arm.2 ∧ (Hit v arm.2 ↔ n = s) := by
  unfold caseArm at h; split at h
  · rename_i e
    obtain ⟨w, t, he, hty, hd, sv, tg, is⟩ := hC.ofValue e rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨b, p, nm⟩, h, rfl⟩ := h
    obtain ⟨n1, n2⟩ := naming_ok (.start (S := []) hA) h he hty hd sv tg
    by_cases hs : n = s
    · obtain ⟨new, γ', c', p1, p2, p3, p4, p5, p6, p7, _⟩ := n2 ((is n).2 hs)
      have e1 : anyPat v [p] = some (some new) := by simp [anyPat, p1]
      refine ⟨rfl, ⟨by rw [e1]; nofun, fun new' h' => ?_⟩, ⟨fun _ => hs, fun _ => ⟨new, e1⟩⟩⟩
      rw [e1] at h'; cases h'
      exact ⟨p2, fun hf => hb _ _ _ _ (hbd hs ▸ p3) p4 p7 (p5 hf)⟩
    · have e1 : anyPat v [p] = some none := by simp [anyPat, n1 fun h => hs ((is n).1 h)]
      exact ⟨rfl, ⟨by rw [e1]; nofun, fun new' h' => by rw [e1] at h'; cases h'⟩, ⟨fun ⟨_, h⟩ => (by rw [e1] at h; cases h), fun h => absurd h hs⟩⟩
  · have hv := hC.ofName rfl
    obtain ⟨t, hd⟩ := hC.type
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, h, rfl⟩ := h
    have ec : c.ctor data n = W.ctor data n := by rw [← hA.state.w]; rfl
    by_cases hs : n = s
    · have e1 : anyPat v [Pat.path (c.ctor data n)] = some (some []) := by rw [hv, ec, hs]; simp [anyPat, Pat.run]
      refine ⟨rfl, ⟨by rw [e1]; nofun, fun new' h' => ?_⟩, ⟨fun _ => hs, fun _ => ⟨_, e1⟩⟩⟩
      rw [e1] at h'; cases h'
      exact ⟨fun _ => rfl, fun hf => hb _ _ _ _ (hbd hs ▸ h) (.start hA) rfl hf⟩
    · have ne : W.ctor data n ≠ W.ctor data s := fun e => hs (ctor_inj hA.state.ok hd hn hC.mem e)
      have e1 : anyPat v [Pat.path (c.ctor data n)] = some none := by rw [hv, ec]; simp [anyPat, Pat.run, ne]
      exact ⟨rfl, ⟨by rw [e1]; nofun, fun new' h' => by rw [e1] at h'; cases h'⟩, ⟨fun ⟨_, h⟩ => (by rw [e1] at h; cases h), fun h => absurd h hs⟩⟩
/-- Which arms are kept. -/
def kept' (other : B) (a : Arm) : Bool := a.2.2.2 || !Model.agreesB a.2.2.1 other
theorem case_other_ok (hr : Good W K M r) (hA : Ghost W c ρ σ γ) (hC : Case W K c ρ data value v s) {key all other}
    (hq : DEv K ρ key (.str s)) (hbd : bd = (cs.lookup s).getD d) (hdn : ∀ c b, d c = some b → Normal b) (hb : Does' W M c ρ σ bd Qi)
    (hall : cs.mapM (fun (p : String × (Cx → Option B)) => caseArm c data value p.1 p.2) = some all) (hcs : ∀ p ∈ cs, p.1 ∈ data.ctors.map (·.1)) (hn : (cs.map (·.1)).Nodup)
    (ho : assumed r c (cs.map fun p => (false, .eqs key p.1)) d = some other) :
    (∀ a ∈ all, Good' M σ v Qi (names γ) a.2 ∧ (Hit v a.2 ↔ a.1 = s)) ∧
      ((∀ a ∈ all, kept' other a = true → a.1 ≠ s) → Free (names γ) (usesB · other) → Runs M σ other Qi) := by
  have arms : ∀ a ∈ all, Good' M σ v Qi (names γ) a.2 ∧ (Hit v a.2 ↔ a.1 = s) := by
    intro a ha
    obtain ⟨p, hp, h⟩ := (mapM_mem hall).1 a ha
    obtain ⟨h1, h2, h3⟩ := case_arm_ok hA hC hb (hcs p hp) (fun e => by rw [hbd, ← e, lookup_of_mem hn hp]; rfl) h
    exact ⟨h2, by rw [h1]; exact h3⟩
  refine ⟨arms, fun hk hf => ?_⟩
  cases hl : cs.lookup s with
  | none =>
    rw [hl] at hbd; have hbd : bd = d := hbd
    subst hbd
    refine assumed_ok hr hA hdn (fun p hp => ?_) hb ho hf
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    have ne : s ≠ q.1 := fun e => by rw [e, lookup_of_mem hn hq'] at hl; cases hl
    have := DEv.eqs (s := q.1) hq
    rwa [decide_eq_false ne] at this
  | some b' =>
    obtain ⟨a, ha, h⟩ := (mapM_mem hall).2 _ (lookup_mem hl)
    have h1 : a.1 = s := (case_arm_ok hA hC hb hC.mem (fun _ => by rw [hbd, hl]; rfl) h).1
    obtain ⟨g, hit⟩ := arms a ha
    obtain ⟨new, hh⟩ := hit.2 h1
    obtain ⟨g1, g2⟩ := g.right new hh
    have hk := fun h => hk a ha h h1
    simp only [kept', Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false, imp_false] at hk
    have := g1 hk.1; subst this
    exact runs_agree hk.2 (g2 fun x hx => (usesB_agrees x _ _ hk.2).trans (hf x hx))

theorem case_final_ok (hA : Ghost W c ρ σ γ) (hC : Case W K c ρ data value v s) (hb : Does' W M c ρ σ bd Qi) (hbd : bd = (cs.lookup s).getD d) {others other final}
    (hin : ∀ n ∈ others, n ∈ data.ctors.map (·.1)) (h : caseLast c data value other (fun n => (cs.lookup n).getD d) others = some final) :
    (∀ g ∈ final, anyPat v g.1 ≠ none) ∧ (s ∈ others → ∃ g ∈ final, Hit v g) ∧ (s ∈ others → (Free (names γ) (usesB · other) → Runs M σ other Qi) →
      ∀ g ∈ final, ∀ new, anyPat v g.1 = some (some new) → (g.2.2 = false → new = []) ∧ (Free (names γ) (usesB · g.2.1) → Runs M (new ++ σ) g.2.1 Qi)) := by
  unfold caseLast at h; split at h
  · cases h; exact ⟨nofun, nofun, nofun⟩
  · rename_i n e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, h, rfl⟩ := h
    obtain ⟨_, g, hit⟩ := case_arm_ok hA hC hb (hin n (.head _)) (fun e => by rw [hbd, e]) h
    simp only [List.mem_singleton, forall_eq, exists_eq_left]
    exact ⟨g.total, fun e => hit.2 e.symm, fun _ _ new hh => ⟨nofun, (g.right new hh).2⟩⟩
  · rename_i n
    cases h
    obtain ⟨t, hd⟩ := hC.type
    have ec : c.ctor data n = W.ctor data n := by rw [← hA.state.w]; rfl
    have run : anyPat v [Pat.path (c.ctor data n)] = some (if W.ctor data n = W.ctor data s then some [] else none) := by
      rw [hC.ofName rfl, ec]; by_cases h : W.ctor data n = W.ctor data s <;> simp [anyPat, Pat.run, h]
    simp only [List.mem_singleton, forall_eq, exists_eq_left]
    refine ⟨by rw [run]; nofun, ?_, ?_⟩
    · rintro rfl; exact ⟨[], by rw [run, ite_eq_left rfl]⟩
    · rintro rfl ho new hh; rw [run, ite_eq_left rfl] at hh; cases hh; exact ⟨fun _ => rfl, ho⟩
  · cases h
    simp only [List.mem_singleton, forall_eq, exists_eq_left]
    exact ⟨nofun, fun _ => ⟨[], rfl⟩, fun _ ho new hh => by cases hh; exact ⟨fun _ => rfl, ho⟩⟩
omit [JHost] in
theorem cases_normal {la key more b} (h : casesOf r c la key cs d more = some b) (hd : ∀ c b, d c = some b → Normal b) (hm : Normal more) : Normal b := by
  simp only [casesOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨other, ho, data, _, h⟩ := h
  split at h; · cases h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨all, _, x, _, h⟩ := h
  split at h
  · cases h; exact normal_then (settle_normal hd ho) hm
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h; exact matchOf_normal hm
omit [JHost] in
theorem cases_free {la key more b D} (h : casesOf r c la key cs d more = some b) (hf : Free D (usesB · b)) : Free D (usesB · more) := by
  simp only [casesOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨other, ho, data, _, h⟩ := h
  split at h; · cases h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨all, _, x, _, h⟩ := h
  split at h
  · cases h; exact (free_then.1 hf).2
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h; exact fun z hz => uses_matchOf (hf z hz)
theorem cases_ok (hW : W.ok = true ∧ cx.w = W) {la key more b} {P : Flow.Body.Ctl Val → Prop} (hr : Good W K M r) (h : casesOf r c la key cs d more = some b) (hnd : (cs.map (·.1)).Nodup)
    (hb : Normal more) (_ : ∀ p ∈ cs, ∀ c b, p.2 c = some b → Normal b) (hdn : ∀ c b, d c = some b → Normal b) (hA : Ghost W c ρ σ γ) (hf : Free (names γ) (usesB · b))
    (hq : DEv K ρ key (.str s)) (hD : Body.Does (bodySide W M cx) c ρ σ ((cs.lookup s).getD d) (Body.After σ (Flow.Body.Then (more = .mk [] none) Val.unit (fun σ => (bodySide W M cx).Runs σ more P) P))) :
    (bodySide W M cx).Runs σ b P := by
  have f2 := cases_free h hf
  -- what the chosen body does, whether or not its variables are gone
  have hB : Does' W M c ρ σ ((cs.lookup s).getD d) fun r => Go' M more (fun r => P (asTold r)) (r.leave σ) :=
    fun c1 b1 σ1 γ1 h1 hA1 hv hf => Runs.imp (hD c1 b1 σ1 γ1 h1 (at_out hW hA1) hv hf) fun r h => after_go h
  have hB' : Does' W M c ρ σ ((cs.lookup s).getD d) (Go' M more fun r => P (asTold r)) :=
    fun c1 b1 σ1 γ1 h1 hA1 hv hf => Runs.imp (hD c1 b1 σ1 γ1 h1 (at_out hW hA1) hv hf) fun r h => after_stay h
  simp only [casesOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨other, ho, data, hdata, h⟩ := h
  split at h; · cases h
  rename_i hcs
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨all, hall, x, hx, h⟩ := h
  simp only [on, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
  obtain ⟨t, hty, hx⟩ := hx
  obtain ⟨t', hty', hdt⟩ := hdata
  rw [hty] at hty'; cases hty'; rw [hA.state.data] at hdt
  obtain ⟨v, hv, hC⟩ := case_ok (x := x) hA.state (key := key) rfl hty hdt (hr _ _ _ _ _ _ hA.state hx) hq
  have hcs : ∀ p ∈ cs, p.1 ∈ data.ctors.map (·.1) := by
    intro p hp
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true', Bool.not_eq_false] at hcs
    exact List.contains_iff_mem.1 (hcs p hp)
  split at h
  · rename_i hemp
    cases h
    obtain ⟨f1, f2⟩ := free_then.1 hf
    refine then_runs hb ((case_other_ok hr hA hC hq rfl hdn hB' hall hcs hnd ho).2 (fun a ha hk => ?_) f1)
    have := List.mem_filter.2 ⟨ha, hk⟩
    rw [show all.filter (kept' other) = [] from List.isEmpty_iff.1 hemp] at this; cases this
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨final, hfin, rfl⟩ := h
    have hfl : (all.filter fun a : Arm => a.2.2.2 || !Model.agreesB a.2.2.1 other) = all.filter (kept' other) := rfl
    have hmu := fun z => uses_matchOf (z := z) (la := la.rust) (x := x) (more := more)
      (arms := merge ((all.filter (kept' other)).map (·.2)) ++ final)
    obtain ⟨harms, hother⟩ := case_other_ok hr hA hC hq rfl hdn hB hall hcs hnd ho
    obtain ⟨m1, m2⟩ := merge_ok (as := (all.filter (kept' other)).map (·.2)) (gs := []) (M := M) (σ := σ) (v := v) (Qi := fun r => Go' M more (fun r => P (asTold r)) (r.leave σ)) (D := names γ)
      nofun (fun g hg => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg; exact (harms a (List.mem_filter.1 ha).1).1)
    -- no arm that is kept is for `s`: it is the last one's turn
    let None' : Prop := ∀ a ∈ all, kept' other a = true → a.1 ≠ s
    have hnone : (∀ g ∈ merge ((all.filter (kept' other)).map (·.2)), ¬ Hit v g) → None' := fun h a ha hk hs => by
      obtain ⟨g, hg, hh⟩ := m2 (.inr ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨ha, hk⟩), (harms a ha).2.2 hs⟩)
      exact h g hg hh
    obtain ⟨l1, l2, l3⟩ := case_final_ok (γ := γ) hA hC hB rfl (fun n hn => (List.mem_filter.1 hn).1) hfin
    have hin : None' → s ∈ (data.ctors.map (·.1)).filter fun n => !(all.filter (kept' other)).any (·.1 == n) := fun h => by
      refine List.mem_filter.2 ⟨hC.mem, ?_⟩
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      exact fun a ha => h a (List.mem_filter.1 ha).1 (List.mem_filter.1 ha).2
    have rs := fun a : Bool => hA.state.reserved (if a then "true" else "false") (by cases a <;> simp [Tree.W.reserved])
    refine matchOf_ok (D := names γ) (v := v) (fun hf => evals_there hf ghost_rel hv) hf hb (fun g hg => ?_) ?_ (fun a => ?_) (fun a => ?_) fun l g l' new h1 h2 h3 => ?_
    · rcases List.mem_append.1 hg with hg | hg
      · exact (m1 g hg).total
      · exact l1 g hg
    · by_cases h : ∃ g ∈ merge ((all.filter (kept' other)).map (·.2)), Hit v g
      · obtain ⟨g, hg, h⟩ := h; exact ⟨g, List.mem_append_left _ hg, h⟩
      · obtain ⟨g, hg, h⟩ := l2 (hin (hnone fun g hg hh => h ⟨g, hg, hh⟩)); exact ⟨g, List.mem_append_right _ hg, h⟩
    · have := (rs a).2; rw [lookup_append] at this; exact (Option.or_eq_none_iff.1 this).2
    · have := (rs a).2; rw [lookup_append] at this
      have := (Option.or_eq_none_iff.1 this).1
      rw [Bool.eq_false_iff]; intro h
      have h := in_vnames.1 (List.contains_iff_mem.1 h); rw [this] at h; cases h
    · have last : (∀ g ∈ merge ((all.filter (kept' other)).map (·.2)), ¬ Hit v g) → g ∈ final →
          (g.2.2 = false → new = []) ∧ (Free (names γ) (usesB · g.2.1) → Runs M (new ++ σ) g.2.1 fun r => Go' M more (fun r => P (asTold r)) (r.leave σ)) :=
        fun h hg => l3 (hin (hnone h)) (hother (hnone h)) g hg new h3
      rcases List.append_eq_append_iff.1 h1 with ⟨a, e1, e2⟩ | ⟨a, e1, e2⟩
      · exact last (fun g hg => h2 g (by rw [e1]; exact List.mem_append_left _ hg)) (by rw [e2]; simp)
      · cases a with
        | nil => simp only [List.append_nil, List.nil_append] at e1 e2; exact last (fun g hg => h2 g (e1 ▸ hg)) (by rw [← e2]; exact .head _)
        | cons a0 a =>
          cases e2
          have hm : g ∈ merge ((all.filter (kept' other)).map (·.2)) := e1 ▸ (by simp)
          exact (m1 g hm).right new h3

/-- **Rust's tests do what is asked of a language's.** -/
theorem splits_ok (hW : W.ok = true ∧ cx.w = W) : Body.SplitsOk (bodySide W M cx) K (Good W K M) (splits W M cx) :=
  { branch_normal := branch_normal, branch_free := branch_free, guard_normal := guard_normal
    branch := fun hr h hb ny nn hg hf hq hD => branch_ok hW hr h hb ny nn (ghost_in hW hg) hf hq hD
    guard := fun hr h ny nn hg hf hq h1 h2 => guard_ok hW hr h ny nn (ghost_in hW hg) hf hq h1 h2
    cases_normal := cases_normal, cases_free := cases_free
    cases := fun hr h hn hb hy hd hg hf hq hD => cases_ok hW hr h hn hb hy hd (ghost_in hW hg) hf hq hD }
/-- **The statements of the general proof with `if` and `switch`, in Rust.** -/
theorem body_if_ok (hW : W.ok = true ∧ cx.w = W) {ex : Nat → Rec} (hr : ∀ n, Good W K M (ex n)) {more} {T : Ty}
    (hM : ∀ n go, Body.GoOk (bodySide W M cx) K T go → Body.GoOk (bodySide W M cx) K T (more n go)) (n : Nat) :
    Body.GoOk (bodySide W M cx) K T (Body.sts (L := bodySide W M cx) T ex (Body.branches (splits W M cx) ex more) n) :=
  body_ok hW hr (Body.branches_ok (splits_ok hW) hr hM) n
end Leanto.Backend.Rust.Tree
