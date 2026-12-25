import Leanto.Backend.Go.GoRun
import Leanto.Backend.Go.GoStmts
import Leanto.Backend.Go.GoSameText
/-!
# The cases of a `switch`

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

theorem swArm_name {go : Flow.Go} {c : Cx} {e : JE} {kt : Ty} {y : String} {tagged : Bool} {p : String × List JS} {a : Arm} (h : swArm go c e kt y tagged p = some a) : a.1 = [p.1] := by
  unfold swArm at h; split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; rfl
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; rfl

theorem run_switch {M : Module} {σ : Model.Env} {v : Val} {x : X} {cs d} {b : Code} {r' : Ctl} (h : Evals M σ x v) (hc : caseOf v cs d = some b) (h' : Gives (stmts · M σ b) r') :
    Gives (stmt · M σ (.switch x cs d)) (Ctl.leave σ r') :=
  (h.bind (k := fun m v => (caseOf v cs d).bind fun b => (stmts m M σ b).map (Ctl.leave σ)) (by rw [hc]; exact Gives.map h')).succ fun _ => by rw [stmt]

end Leanto.Backend.Go.Tree
