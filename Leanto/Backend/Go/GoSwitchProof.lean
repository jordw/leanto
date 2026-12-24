import Leanto.Backend.Go.GoTestProof
import Leanto.Backend.Go.GoSameText
/-!
# `switch`

Cases that do what the default does aren't written, and those that do the same are written once; one that is left is an `if`.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Leanto.Backend.TypeScript (leaves leavesS leavesC)
open Leanto.Backend.Go (Data Kind)
open Check.Read Model
attribute [local instance] goLang

/-! ## The case for a constructor -/

/-- What is done for `n`, and whether it uses the value's name. -/
def chosen (n : String) (dl : Code) (as : List Arm) : Code × Bool := match as.find? (·.1.contains n) with | some a => a.2 | none => (dl, false)
/-- The same, but for what is written alike. -/
def Alike (a b : Code × Bool) : Prop := a = b ∨ a.2 = b.2 ∧ sameSs a.1 b.1 = true
theorem chosen_cons {n dl a as} : chosen n dl (a :: as) = if a.1.contains n then a.2 else chosen n dl as := by
  unfold chosen; rw [List.find?_cons]; cases a.1.contains n <;> rfl
theorem chosen_app {n dl as bs} (h : as.any (·.1.contains n) = true) : chosen n dl (as ++ bs) = chosen n dl as := by
  induction as with
  | nil => cases h
  | cons a as ih =>
    rw [List.cons_append, chosen_cons, chosen_cons]; split; rfl
    rename_i hn; rw [List.any_cons, Bool.or_eq_true] at h; exact ih (h.resolve_left hn)
theorem chosen_skip {n dl as bs} (h : as.any (·.1.contains n) = false) : chosen n dl (as ++ bs) = chosen n dl bs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.cons_append, chosen_cons, h.1, ih h.2]; rfl
/-- Leaving out the cases that do what the default does. -/
theorem chosen_filter {n dl} : ∀ {as : List Arm}, (as.map (·.1)).Nodup → (∀ a ∈ as, ∃ k, a.1 = [k]) →
    Alike (chosen n dl as) (chosen n dl (as.filter fun a => a.2.2 || !sameSs a.2.1 dl))
  | [], _, _ => .inl rfl
  | a :: as, hn, h1 => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have ih := chosen_filter (n := n) (dl := dl) hn.2 fun a h => h1 a (.tail _ h)
    obtain ⟨k, hk⟩ := h1 a (.head _)
    rw [chosen_cons, List.filter_cons]
    split
    · rename_i hc
      split; · rw [chosen_cons, ite_eq_left hc]; exact .inl rfl
      rename_i hg; simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at hg
      have : chosen n dl (as.filter fun a => a.2.2 || !sameSs a.2.1 dl) = (dl, false) := by
        unfold chosen
        have : (as.filter fun a => a.2.2 || !sameSs a.2.1 dl).find? (·.1.contains n) = none := by
          rw [List.find?_eq_none]; intro b hb hc'
          have hb := (List.mem_filter.1 hb).1
          obtain ⟨k', hk'⟩ := h1 b (.tail _ hb)
          rw [hk] at hc; rw [hk'] at hc'
          simp at hc hc'; subst hc hc'
          exact hn.1 (by rw [hk, ← hk']; exact List.mem_map_of_mem (f := (·.1)) hb)
        rw [this]
      rw [this]; exact .inr hg
    · rename_i hc; split
      · rw [chosen_cons, ite_eq_right hc]; exact ih
      · exact ih

/-- One step of `merge`. -/
def mergeOne (gs : List Arm) (a : Arm) : List Arm :=
  if !a.2.2 && gs.any (fun g => !g.2.2 && sameSs g.2.1 a.2.1) then gs.map fun g => if !g.2.2 && sameSs g.2.1 a.2.1 then (g.1 ++ a.1, g.2) else g
  else gs ++ [a]
theorem merge_eq (as : List Arm) : merge as = as.foldl mergeOne [] := rfl
theorem chosen_map {n dl} {f : Arm → Arm} : ∀ {gs : List Arm}, (∀ g ∈ gs, (f g).1.contains n = g.1.contains n ∧ (f g).2 = g.2) → chosen n dl (gs.map f) = chosen n dl gs
  | [], _ => rfl
  | g :: gs, h => by
    obtain ⟨h1, h2⟩ := h g (.head _)
    rw [List.map_cons, chosen_cons, chosen_cons, h1, h2, chosen_map fun g h' => h g (.tail _ h')]
theorem any_map {n} {f : Arm → Arm} : ∀ {gs : List Arm}, (∀ g ∈ gs, (f g).1.contains n = g.1.contains n) → (gs.map f).any (·.1.contains n) = gs.any (·.1.contains n)
  | [], _ => rfl
  | g :: gs, h => by rw [List.map_cons, List.any_cons, List.any_cons, h g (.head _), any_map fun g h' => h g (.tail _ h')]
/-- A case for something else changes nothing. -/
theorem merge_other {n dl gs} {a : Arm} (h : a.1.contains n = false) :
    chosen n dl (mergeOne gs a) = chosen n dl gs ∧ (mergeOne gs a).any (·.1.contains n) = gs.any (·.1.contains n) := by
  unfold mergeOne; split
  · have : ∀ g ∈ gs, ((if !g.2.2 && sameSs g.2.1 a.2.1 then (g.1 ++ a.1, g.2) else g : Arm)).1.contains n = g.1.contains n ∧ ((if !g.2.2 && sameSs g.2.1 a.2.1 then (g.1 ++ a.1, g.2) else g : Arm)).2 = g.2 := by
      intro g _; split
      · refine ⟨?_, rfl⟩; dsimp only; rw [List.contains_eq_any_beq, List.any_append, ← List.contains_eq_any_beq, ← List.contains_eq_any_beq, h, Bool.or_false]
      · exact ⟨rfl, rfl⟩
    exact ⟨chosen_map this, any_map fun g hg => (this g hg).1⟩
  · constructor
    · cases hg : gs.any (·.1.contains n) with
      | true => exact chosen_app hg
      | false =>
        rw [chosen_skip hg]
        have : chosen n dl gs = chosen n dl (gs ++ []) := by rw [List.append_nil]
        rw [this, chosen_skip hg, chosen_cons, h]; rfl
    · rw [List.any_append, List.any_cons, h]; simp
theorem merge_done {n dl} : ∀ {as gs : List Arm}, (∀ a ∈ as, a.1.contains n = false) → chosen n dl (as.foldl mergeOne gs) = chosen n dl gs
  | [], _, _ => rfl
  | a :: as, gs, h => by rw [List.foldl_cons, merge_done fun a h' => h a (.tail _ h'), (merge_other (h a (.head _))).1]
theorem chosen_merged {n dl} {a : Arm} (h : a.1.contains n = true) : ∀ {gs : List Arm}, gs.any (·.1.contains n) = false → gs.any (fun g => !g.2.2 && sameSs g.2.1 a.2.1) = true → a.2.2 = false →
    Alike (chosen n dl (gs.map fun g => if !g.2.2 && sameSs g.2.1 a.2.1 then (g.1 ++ a.1, g.2) else g)) a.2
  | [], _, h, _ => by cases h
  | g :: gs, hn, hg, hu => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hn
    rw [List.map_cons, chosen_cons]
    cases hs : !g.2.2 && sameSs g.2.1 a.2.1 with
    | true =>
      have : (g.1 ++ a.1).contains n = true := by
        rw [List.contains_eq_any_beq, List.any_append, ← List.contains_eq_any_beq, ← List.contains_eq_any_beq, h, Bool.or_true]
      simp only [ite_true, this]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
      exact .inr ⟨hs.1.trans hu.symm, hs.2⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, hn.1]
      exact chosen_merged h hn.2 (by simpa [hs] using hg) hu
theorem chosen_merge {n dl} : ∀ {as gs : List Arm}, (as.map (·.1)).Nodup → (∀ a ∈ as, ∃ k, a.1 = [k]) → gs.any (·.1.contains n) = false →
    Alike (chosen n dl (as.foldl mergeOne gs)) (chosen n dl as)
  | [], gs, _, _, hg => .inl (by
      have : chosen n dl gs = chosen n dl (gs ++ []) := by rw [List.append_nil]
      rw [List.foldl_nil, this, chosen_skip hg])
  | a :: as, gs, hn, h1, hg => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨k, hk⟩ := h1 a (.head _)
    rw [List.foldl_cons, chosen_cons]
    cases hc : a.1.contains n with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact chosen_merge hn.2 (fun a h => h1 a (.tail _ h)) ((merge_other (dl := dl) hc).2.trans hg)
    | true =>
      simp only [ite_true]
      rw [merge_done]
      · unfold mergeOne; split
        · rename_i hs; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
          exact chosen_merged hc hg hs.2 hs.1
        · rw [chosen_skip hg, chosen_cons, hc]; exact .inl rfl
      · intro b hb
        obtain ⟨k', hk'⟩ := h1 b (.tail _ hb)
        cases hc' : b.1.contains n with
        | false => rfl
        | true =>
          rw [hk] at hc; rw [hk'] at hc'; simp at hc hc'; subst hc hc'
          exact absurd (by rw [hk, ← hk']; exact List.mem_map_of_mem (f := (·.1)) hb) hn.1

theorem merge_mem {as : List Arm} : ∀ {gs : List Arm}, ∀ g ∈ as.foldl mergeOne gs, ∀ n ∈ g.1, (∃ g ∈ gs, n ∈ g.1) ∨ ∃ a ∈ as, n ∈ a.1 := by
  induction as with
  | nil => exact fun g hg n hn => .inl ⟨g, hg, hn⟩
  | cons a as ih =>
    intro gs g hg n hn
    rcases ih g hg n hn with ⟨g', h1, h2⟩ | ⟨b, h1, h2⟩
    · unfold mergeOne at h1; split at h1
      · obtain ⟨g0, h3, rfl⟩ := List.mem_map.1 h1
        split at h2
        · rcases List.mem_append.1 h2 with h2 | h2; exact .inl ⟨g0, h3, h2⟩; exact .inr ⟨a, .head _, h2⟩
        · exact .inl ⟨g0, h3, h2⟩
      · rcases List.mem_append.1 h1 with h1 | h1
        · exact .inl ⟨g', h1, h2⟩
        · simp at h1; subst h1; exact .inr ⟨g', .head _, h2⟩
    · exact .inr ⟨b, .tail _ h1, h2⟩

section
variable [JHost] {W : W} {t : Ty} {d : Data}
omit [JHost] in
theorem case_chosen (hW : W.ok = true) (hd : W.data t = some d) {n fl} (hn : n ∈ d.ctors.map (·.1)) {C : String → String} (hC : ∀ k, C k = W.ctor d k) {body : Code → Code} {dl : Code} :
    ∀ {gs : List Arm}, (∀ g ∈ gs, ∀ k ∈ g.1, k ∈ d.ctors.map (·.1)) →
    caseOf (.data (W.ctor d n) fl) (gs.map fun (ns, ss, _) => (ns.map fun n => X.id (C n), none, body ss)) (some (body dl)) = some (body (chosen n dl gs).1)
  | [], _ => rfl
  | g :: gs, h => by
    obtain ⟨ns, ss, u⟩ := g
    have hl : (ns.map fun n => X.id (C n)).filterMap labelOf = ns.map (W.ctor d ·) := by
      rw [List.filterMap_map]; simp only [Function.comp_def, labelOf, hC]; exact List.filterMap_eq_map (f := fun k => W.ctor d k) ▸ rfl
    have hc : (ns.map (W.ctor d ·)).contains (W.ctor d n) = ns.contains n := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
      exact ⟨fun ⟨k, h1, h2⟩ => ctor_inj hW hd (h _ (.head _) k h1) hn h2 ▸ h1, fun h => ⟨n, h, rfl⟩⟩
    rw [List.map_cons, chosen_cons, caseOf, hl]
    simp only [isOf, hc, Option.bind_some]
    split; rfl
    exact case_chosen hW hd hn hC fun g h' => h g (.tail _ h')

omit [JHost] in
/-- The arms, each made from its case. -/
theorem arms_ok {F : String × List JS → Option Arm} (hF : ∀ p a, F p = some a → a.1 = [p.1]) {n dl} : ∀ {cs : List (String × List JS)} {as}, cs.mapM F = some as →
    as.map (·.1) = cs.map (fun p => [p.1]) ∧ (∀ b, cs.lookup n = some b → ∃ a, F (n, b) = some a ∧ chosen n dl as = a.2) ∧ (cs.lookup n = none → chosen n dl as = (dl, false))
  | [], as, h => by cases h; exact ⟨rfl, nofun, fun _ => rfl⟩
  | (k, b) :: cs, as, h => by
    rw [List.mapM_cons] at h
    obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨as, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨i1, i2, i3⟩ := arms_ok hF (n := n) (dl := dl) h2
    have ha := hF _ _ h1
    refine ⟨by rw [List.map_cons, List.map_cons, i1, ha], ?_, ?_⟩
    · intro b' hb
      rw [chosen_cons, ha]
      by_cases e : n = k
      · subst e; rw [look_cons_eq] at hb; cases hb
        exact ⟨a, h1, by simp⟩
      · rw [look_cons_ne e] at hb
        obtain ⟨a', x1, x2⟩ := i2 b' hb
        exact ⟨a', x1, by simpa [e] using x2⟩
    · intro hb
      by_cases e : n = k
      · subst e; rw [look_cons_eq] at hb; cases hb
      · rw [look_cons_ne e] at hb
        rw [chosen_cons, ha]; simpa [e] using i3 hb
end

theorem swArm_name {go : Go} {c : Cx} {e : JE} {kt : Ty} {y : String} {tagged : Bool} {p : String × List JS} {a : Arm} (h : swArm go c e kt y tagged p = some a) : a.1 = [p.1] := by
  unfold swArm at h; split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; rfl
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; rfl

/-! ## All of it -/

section
variable [JHost] {W : W} {N : Names} {K : Calls} {M : Module} {c : Cx} {ρ : JEnv} {σ : Model.Env} {T kt : Ty} {d : Data} {w : J} {v : Val} {y n : String}
  {last : Bool} {b0 rest : List JS} {o o1 : Verification.Out} {r : Rec} {go : Go} {k e : JE} {s s' : Tree.Out}

omit [JHost] in
theorem run_switch {x : X} {cs d} {b : Code} {r' : Ctl} (h : Evals M σ x v) (hc : caseOf v cs d = some b) (h' : Gives (stmts · M σ b) r') :
    Gives (stmt · M σ (.switch x cs d)) (Ctl.leave σ r') :=
  (h.bind (k := fun m v => (caseOf v cs d).bind fun b => (stmts m M σ b).map (Ctl.leave σ)) (by rw [hc]; exact Gives.map h')).succ fun _ => by rw [stmt]
/-- `ss` does what `b0` does, which ends as `o1`; and it does if `y` is `v`. -/
def Free' (W : Tree.W) (N : Names) (M : Module) (T : Ty) (c : Cx) (b0 : List JS) (ρ : JEnv) (o1 : Verification.Out) (ss : Code) : Prop :=
  ∀ σ, At W N c ρ σ → ∃ r, Gives (stmts · M σ ss) r ∧ Ok W T false c (sets b0) (giving · b0) ρ σ o1 r
def Served (W : Tree.W) (N : Names) (M : Module) (T : Ty) (c : Cx) (b0 : List JS) (ρ : JEnv) (o1 : Verification.Out) (y : String) (v : Val) (p : Code × Bool) : Prop :=
  (∀ σ, At W N c ρ σ → ∃ r, Gives (stmts · M ((y, v) :: σ) p.1) r ∧ Ok W T false c (sets b0) (giving · b0) ρ σ o1 r) ∧ (p.2 = false → Free' W N M T c b0 ρ o1 p.1)
omit [JHost] in
theorem Free'.served {ss} (hy : ∀ σ, At W N c ρ σ → y ∉ c.taken) (h : Free' W N M T c b0 ρ o1 ss) {u} : Served W N M T c b0 ρ o1 y v (ss, u) :=
  ⟨fun σ hs => by obtain ⟨r, a, b⟩ := h _ (hs.one (hy σ hs)); exact ⟨r, a, b.one hs (hy σ hs) rfl rfl fun _ h => h⟩, fun _ => h⟩
omit [JHost] in
theorem Alike.served {a b : Code × Bool} (h : Alike a b) : Served W N M T c b0 ρ o1 y v a ↔ Served W N M T c b0 ρ o1 y v b := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact Iff.rfl
  · have : ∀ n σ, stmts n M σ a.1 = stmts n M σ b.1 := fun n => (same_runs n).1 _ _ h2
    simp only [Served, Free', this, h1]

theorem arm_ok (hgo : GoOk W N K M T go) (he : DEv K ρ e w) (hv : Same W kt w v) (hd : W.data kt = some d) {tagged : Bool} (hi : tagged = true → Is d n w)
    (hD : DSs K ρ b0 o1) {a : Arm} (h : swArm go c e kt y tagged (n, b0) = some a) (hy : y ∉ c.taken) : Served W N M T c b0 ρ o1 y v a.2 := by
  unfold swArm at h; split at h
  · rename_i ht
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ss, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h1, hput⟩ := keeps_eq h1
    cases h
    have key : ∀ σ, At W N c ρ σ → ∃ r, Gives (stmts · M ((y, v) :: σ) ss) r ∧ Ok W T false c (sets b0) (giving · b0) ρ σ o1 r := by
      intro σ hs
      obtain ⟨r, a, b⟩ := hgo _ _ _ _ ρ h1 _ o1 (hs.fact hy he hq hv hd (hi ht)) hD
      exact ⟨r, a, b.one hs hy rfl rfl fun _ h => .tail _ h⟩
    refine ⟨key, fun hu σ hs => ?_⟩
    obtain ⟨r, a, b⟩ := key σ hs
    exact unused_ok hu hput a b
  · obtain ⟨ss, h1, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact Free'.served (fun _ _ => hy) fun σ hs => hgo _ _ _ _ ρ h1 σ o1 hs hD

theorem swBody_ok (hq : ∀ c t e, Quiet (r c false t e)) (hr : Good W K M r) (hgo : GoOk W N K M T go) {x : X} {tagged : Bool} {cs : List (String × List JS)} {dd : List JS} {ss : Code}
    (h : swBody r go c last k e tagged kt d x cs dd rest s = some (ss, s')) (hs : At W N c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken)
    (hx : Evals M σ x v) (hsv : Same W kt w v) (hv : ∃ fl, v = .data (W.ctor d n) fl) (he : DEv K ρ e w) (hd : W.data kt = some d) (hn : n ∈ d.ctors.map (·.1))
    (hi : tagged = true → Is d n w) (hk : DEv K ρ k (.str n)) (hD : DSs K ρ ((cs.lookup n).getD dd) o1) (hj : Joins K ρ rest o1 o) :
    ∃ σ' r, Step M s s' σ σ' ∧ Gives (stmts · M σ' ss) r ∧ Ok W T last c (sets (.switch k cs dd :: rest)) (giving · (.switch k cs dd :: rest)) ρ σ' o r := by
  have hb : DSel K ρ (.switch k cs dd) ((cs.lookup n).getD dd) := .switch hk
  generalize hb0 : (cs.lookup n).getD dd = b0 at *
  obtain ⟨hy, hy'⟩ := hs.fresh (x := c.hint e)
  unfold swBody at h; dsimp only at h
  generalize c.free c.taken (c.hint e) = y at *
  obtain ⟨dl, h1, h⟩ := of_bind.1 h
  obtain ⟨arms, h2, h⟩ := of_bind.1 h
  split at h; · exact (none_eq.1 h).elim
  rename_i hg; simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, Decidable.not_not, List.any_eq_true, not_exists, not_and, Option.isNone_iff_eq_none] at hg
  obtain ⟨hnd, hct⟩ := hg
  obtain ⟨more, h3, h⟩ := of_bind.1 h
  have hmore : ∀ ρ', o1 = .next ρ' → (Verification.pop ρ ρ').map (·.1) = ρ.map (·.1) → Right W N K M T (c.past (.switch k cs dd)) last rest (Verification.pop ρ ρ') more := fun _ _ _ => hgo _ _ _ _ _ h3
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
  have hdl : cs.lookup n = none → Free' W N M T c b0 ρ o1 dl := by
    intro hno σ hs
    rw [hno] at hb0; cases hb0
    have run : ∀ {c' : Cx}, assuming r go c' false (cs.map fun (n, _) => (false, .eqs k n)) dd = some dl → Right W N K M T c' false dd ρ dl := fun h => by
      refine assuming_ok hq hr hgo h fun p hp => ?_
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
      have : n ≠ q.1 := by rintro rfl; exact absurd (List.mem_map_of_mem (f := (·.1)) hq') (fun h => by rw [in_vnames, hno] at h; cases h)
      have := DEv.eqs (s := q.1) hk; rwa [decide_eq_false ‹_›] at this
    split at h1
    · obtain ⟨r, a, b⟩ := run h1 σ o1 (hs.wide fun _ h => .tail _ h) hD
      exact ⟨r, a, b.same hs rfl rfl fun _ h => h⟩
    · exact run h1 σ o1 hs hD
  have serve : Served W N M T c b0 ρ o1 y v (chosen n dl arms) := by
    cases hc : cs.lookup n with
    | none => rw [a3 hc]; exact (hdl hc).served fun _ _ => hy
    | some b =>
      obtain ⟨a, h4, h5⟩ := a2 b hc
      rw [hc] at hb0; cases hb0
      rw [h5]; exact arm_ok hgo he hsv hd hi hD h4 hy
  have single : ∀ a ∈ arms, ∃ k, a.1 = [k] := fun a h => by obtain ⟨k, _, e⟩ := names1 a h; exact ⟨k, e⟩
  replace serve := (chosen_filter (n := n) (dl := dl) nd single).served.1 serve
  have sub := List.filter_sublist (p := fun a : Arm => a.2.2 || !sameSs a.2.1 dl) (l := arms)
  generalize arms.filter (fun a => a.2.2 || !sameSs a.2.1 dl) = arms' at *
  have nd' := nd.sublist (sub.map (·.1))
  have single' : ∀ a ∈ arms', ∃ k, a.1 = [k] := fun a h => single a (sub.subset h)
  -- several cases
  have several : ∀ {ss}, ss = S.switch x ((merge arms').map fun (ns, ss, _) => (ns.map fun n => .id (c.ctor d n), none, if arms'.any (·.2.2) then .decl y "" (some x) :: ss else ss))
        (some (if arms'.any (·.2.2) then .decl y "" (some x) :: dl else dl)) :: more →
      ∃ r, Gives (stmts · M σ ss) r ∧ Ok W T last c (sets (.switch k cs dd :: rest)) (giving · (.switch k cs dd :: rest)) ρ σ o r := by
    rintro _ rfl
    have hm := chosen_merge (n := n) (dl := dl) (gs := []) nd' single' rfl
    replace serve := hm.served.2 serve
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
    show ∃ r, Gives (stmts · M σ ([_] ++ more)) r ∧ _
    refine sub_ok hs hb hj ?_ hmore
    · have cc := case_chosen (body := fun ss => if arms'.any (·.2.2) = true then S.decl y "" (some x) :: ss else ss) (dl := dl) (fl := fl) hs.state.ok hd hn (C := c.ctor d) (fun k => hs.state.ctor d k) mem
      have hrun : ∃ r, Gives (stmts · M σ (if arms'.any (·.2.2) = true then S.decl y "" (some x) :: (chosen n dl (merge arms')).1 else (chosen n dl (merge arms')).1)) r ∧
          Ok W T false c (sets b0) (giving · b0) ρ σ o1 r := by
        split
        · obtain ⟨r, a, b⟩ := serve.1 σ hs
          exact ⟨r, stmts_cons (run_decl hx hsv.held hy') a, b⟩
        · rename_i hno
          refine serve.2 ?_ σ hs
          have none : ∀ a ∈ arms', a.2.2 = false := by simpa using hno
          have e : (chosen n dl (merge arms')).2 = (chosen n dl arms').2 := by rcases hm with e | e; exact congrArg (·.2) e; exact e.1
          rw [e]; unfold chosen; split
          · rename_i hf; exact none _ (List.mem_of_find?_eq_some hf)
          · rfl
      obtain ⟨r, a, b⟩ := hrun
      refine ⟨_, gives_one (r := Ctl.leave σ r) ?_, b.leave⟩
      exact run_switch hx cc a
  -- the only case
  have only : ∀ {m b fs a}, arms' = [a] → cs.filter (fun (n, _) => arms'.any (·.1 == [n])) = (m, b) :: fs → (n = m → b0 = b) ∧ (n ≠ m → Free' W N M T c b0 ρ o1 dl) := by
    rintro m b fs a rfl hf
    have hm : (m, b) ∈ cs.filter (fun (n, _) => [a].any (·.1 == [n])) := hf ▸ .head _
    obtain ⟨hm, ha⟩ := List.mem_filter.1 hm
    have ha : a.1 = [m] := by simpa using ha
    refine ⟨by rintro rfl; rw [lookup_of_mem hnd hm] at hb0; exact hb0.symm, fun hne => ?_⟩
    rw [chosen_cons, ha, ite_eq_right (by simpa using hne)] at serve; exact serve.2 rfl
  have tested : ∀ {m b} {bs : Code} {st s1}, (n = m → b0 = b) → test r go c (.eqs k m) b bs s = some (st, s1) →
      ∀ b' o', (n ≠ m → Free' W N M T c b' ρ o' bs ∧ DSs K ρ b' o') → (n = m → b' = b0 ∧ o' = o1) →
      ∃ σ' r, Step M s s1 σ σ' ∧ Gives (stmt · M σ' st) r ∧ Ok W T false c (sets b') (giving · b') ρ σ' o' r := by
    intro m b bs st s1 hbm ht b' o' h5 h6
    have hv := DEv.eqs (s := m) hk
    by_cases e : n = m
    · obtain ⟨rfl, rfl⟩ := h6 e
      have hbb := hbm e; subst hbb
      rw [decide_eq_true e] at hv
      have := test_ok (b' := ([] : List JS)) (tt := true) hq hr hgo ht (by intro h; cases h) hs hl hv hD
      exact this
    · obtain ⟨h7, h8⟩ := h5 e
      rw [decide_eq_false e] at hv
      simpa using test_ok hq hr hgo ht (fun _ => h7) hs hl hv (by simpa using h8)
  generalize hf : cs.filter (fun (n, _) => arms'.any (·.1 == [n])) = fs at h only
  cases arms' with
  | nil =>
    obtain ⟨rfl, rfl⟩ := pure_eq.1 h
    obtain ⟨r, a, b⟩ := sequence_ok hs hb hj (serve.2 rfl σ hs) hmore
    exact ⟨σ, r, .refl _ _, a, b⟩
  | cons a as =>
    cases as with
    | cons a' as => obtain ⟨e, rfl⟩ := pure_eq.1 h; obtain ⟨r, a, b⟩ := several e; exact ⟨σ, r, .refl _ _, a, b⟩
    | nil =>
      cases fs with
      | nil => obtain ⟨e, rfl⟩ := pure_eq.1 h; obtain ⟨r, a, b⟩ := several e; exact ⟨σ, r, .refl _ _, a, b⟩
      | cons p fs =>
        obtain ⟨m, b⟩ := p
        dsimp only at h
        obtain ⟨h5, h10⟩ := only rfl rfl
        split at h
        · rename_i hlv
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hlv
          obtain ⟨st, s1, h4, h'⟩ := bind_eq.1 h
          obtain ⟨rfl, rfl⟩ := pure_eq.1 h'
          clear h
          obtain ⟨hlv, rfl⟩ := hlv
          by_cases e : n = m
          · obtain ⟨σ', r, st, h6, h7⟩ := tested h5 h4 b0 o1 (fun h => absurd e h) fun _ => ⟨rfl, rfl⟩
            obtain ⟨r, h8, h9⟩ := sub_ok (last := last) (more := dl) (hs.more (st.more.less hl)) hb hj ⟨r, gives_one h6, h7⟩
              fun ρ' h _ => absurd h (no_next hD (h5 e ▸ hlv))
            exact ⟨σ', r, st, h8, h9⟩
          · obtain ⟨σ', r, st, h6, h7⟩ := tested h5 h4 [] (.next ρ) (fun _ => ⟨fun σ hs => right_nil (K := K) (last := false) σ _ hs .nil, .nil⟩) fun h => absurd h e
            have hs1 := hs.more (st.more.less hl)
            cases h7 with | next h7 =>
            have hs2 := h7.at hs1 rfl (c1 := c) ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => .inl h, fun f h => ⟨h, fun _ _ => nofun⟩, fun f h => ⟨h, fun _ _ => nofun⟩⟩
            obtain ⟨r, h8, h9⟩ := h10 e _ hs2
            obtain ⟨r, h8, h9⟩ := sub_ok (last := last) (more := []) hs1 hb hj ⟨r, stmts_cons h6 h8, h7.ok h9 (.same rfl rfl fun _ h => h) (.same rfl rfl fun _ h => h) (fun _ _ => nofun) fun _ _ h => h⟩
              fun _ _ _ => right_nil
            exact ⟨σ', r, st, by simpa using h8, h9⟩
        · obtain ⟨st, s1, h4, h⟩ := bind_eq.1 h
          obtain ⟨rfl, rfl⟩ := pure_eq.1 h
          obtain ⟨σ', r, st, h6, h7⟩ := tested h5 h4 b0 o1 (fun e => ⟨h10 e, hD⟩) fun _ => ⟨rfl, rfl⟩
          obtain ⟨r, h8, h9⟩ := sub_ok (last := last) (more := more) (hs.more (st.more.less hl)) hb hj ⟨r, gives_one h6, h7⟩ hmore
          exact ⟨σ', r, st, h8, h9⟩

theorem switch_ok (hq : ∀ c t e, Quiet (r c false t e)) (hr : Good W K M r) (hgo : GoOk W N K M T go) {cs : List (String × List JS)} {dd : List JS} {ss : Code}
    (h : stSwitch r go c last k cs dd rest s = some (ss, s')) (hs : At W N c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (hd : DSs K ρ (.switch k cs dd :: rest) o) :
    ∃ σ' r, Step M s s' σ σ' ∧ Gives (stmts · M σ' ss) r ∧ Ok W T last c (sets (.switch k cs dd :: rest)) (giving · (.switch k cs dd :: rest)) ρ σ' o r := by
  obtain ⟨b0, o1, hb, hD, hj⟩ := sub_inv (s := .switch k cs dd) trivial hd
  cases hb with | switch hk =>
  rename_i n
  have on : ∀ {e tagged}, swOn r go c last k e tagged cs dd rest s = some (ss, s') → (∃ w, DEv K ρ e w ∧ ∀ v t d, Same W t w v → W.data t = some d →
      (∃ fl, v = .data (W.ctor d n) fl) ∧ n ∈ d.ctors.map (·.1) ∧ (tagged = true → Is d n w)) →
      ∃ σ' r, Step M s s' σ σ' ∧ Gives (stmts · M σ' ss) r ∧ Ok W T last c (sets (.switch k cs dd :: rest)) (giving · (.switch k cs dd :: rest)) ρ σ' o r := by
    rintro e tagged h ⟨w, he, hw⟩
    obtain ⟨kt, _, h⟩ := of_bind.1 h
    obtain ⟨d, hd, h⟩ := of_bind.1 h
    rw [hs.state.data] at hd
    obtain ⟨x, s₁, h1, h⟩ := bind_eq.1 h
    have h := get_bind h
    obtain ⟨σ', v, st, hx, hsv⟩ := hr c true kt e s ρ σ w hs.state hl he x s₁ h1
    obtain ⟨hv, hn, hi⟩ := hw v kt d hsv hd
    have hs1 := hs.more (st.more.less hl)
    obtain ⟨σ2, r, st2, a, b⟩ := swBody_ok hq hr hgo h (hs1.wide fun y hy => st.taken y (hl y hy)) (fun _ h => h) hx.now hsv hv he hd hn hi hk hD hj
    exact ⟨σ2, r, st.trans st2, a, b.same (hs1.more (st2.more.less fun y hy => st.taken y (hl y hy))) rfl rfl fun _ h => h⟩
  unfold stSwitch at h; split at h
  · refine on h ?_
    generalize hj : J.str n = j at hk
    cases hk with | mem he ho =>
    subst hj
    refine ⟨_, he, fun v t d hsv hd => ?_⟩
    obtain ⟨hpl, hu⟩ := tag_tagged hs.state.ok hsv hd rfl ho
    obtain ⟨k', fs, js, vs, h2, _, e', rfl, hi⟩ := is_union hs.state.ok hsv hd hpl hu
    cases e'; simp [List.lookup] at ho; subst ho
    exact ⟨⟨_, rfl⟩, List.mem_map_of_mem (f := (·.1)) (lookup_mem h2), fun _ => (hi _).2 rfl⟩
  · refine on h ⟨_, hk, fun v t d hsv hd => ⟨?_, ?_, nofun⟩⟩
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
end

end Leanto.Backend.Go.Tree
