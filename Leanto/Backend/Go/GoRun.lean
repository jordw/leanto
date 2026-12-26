import Leanto.Backend.Go.GoExprProof
import Leanto.Backend.Go.GoUnused
import Leanto.Backend.Go.GoFuel
/-!
# Running Go's statements

What each statement does, for the proof of Go's own way to write them (GoBody.lean).
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Check.Read Model
attribute [local instance] goLang

/-- Go's statements. -/
abbrev Code := List S

variable {W : W} {M : Module} {c : Cx} {σ σ' σ1 : Model.Env} {t : Ty} {d : Data} {w : J} {v u : Val} {y k : String} {r r' : Ctl} {ss a : List S}

theorem set_look {z} : ∀ {σ : Model.Env}, (Model.set σ y v).lookup z = if z = y then (σ.lookup y).map (fun _ => v) else σ.lookup z
  | [] => by simp [Model.set]
  | (a, b) :: σ => by
    have ih := set_look (z := z) (σ := σ)
    unfold Model.set; by_cases e : a = y
    · subst e; rw [ite_eq_left rfl]; by_cases hz : z = a
      · subst hz; simp [List.lookup]
      · rw [look_cons_ne hz, look_cons_ne hz, ite_eq_right hz]
    · rw [ite_eq_right e]
      by_cases hz : z = a
      · subst hz; rw [look_cons_eq, look_cons_eq, ite_eq_right e]
      · rw [look_cons_ne hz, look_cons_ne hz, look_cons_ne (Ne.symm e), ih]
theorem set_names : ∀ {σ : Model.Env}, (Model.set σ y v).map (·.1) = σ.map (·.1)
  | [] => rfl
  | (a, b) :: σ => by unfold Model.set; split; · rename_i e; subst e; rfl
                      · simp only [List.map_cons, set_names]

theorem gives_nil : Gives (stmts · M σ []) (.next σ) := (Gives.const rfl).succ fun _ => by rw [stmts]
theorem gives_app {b : List S} (h : Gives (stmts · M σ a) (.next σ1)) (h' : Gives (stmts · M σ1 b) r) : Gives (stmts · M σ (a ++ b)) r := by
  obtain ⟨n, h⟩ := h
  replace h := h n (Nat.le_refl _)
  induction a generalizing σ n with
  | nil =>
    cases n with
    | zero => simp [stmts] at h
    | succ n => simp only [stmts, Option.some.injEq, Ctl.next.injEq] at h; subst h; exact h'
  | cons s a ih =>
    cases n with
    | zero => simp [stmts] at h
    | succ n =>
      simp only [stmts] at h
      cases hs : stmt n M σ s with
      | none => rw [hs] at h; cases h
      | some r0 =>
        rw [hs] at h
        cases r0 with
        | ret => cases h
        | cont => cases h
        | next σ2 => exact stmts_cons (once_gives (fun n => (up n).st _ _) hs) (ih _ h)
/-- What doesn't come to its end does the same with more after it. -/
theorem gives_stop {b : List S} (hr : ∀ σ1, r ≠ .next σ1) (h : Gives (stmts · M σ a) r) : Gives (stmts · M σ (a ++ b)) r := by
  obtain ⟨n, h⟩ := h
  replace h := h n (Nat.le_refl _)
  refine once_gives (n := n) (fun n => (up n).sts _ _) ?_
  induction a generalizing σ n with
  | nil =>
    cases n with
    | zero => simp [stmts] at h
    | succ n => simp only [stmts, Option.some.injEq] at h; exact absurd h.symm (hr _)
  | cons s a ih =>
    cases n with
    | zero => simp [stmts] at h
    | succ n =>
      simp only [stmts, List.cons_append] at h ⊢
      cases hs : stmt n M σ s with
      | none => rw [hs] at h; cases h
      | some r0 =>
        rw [hs] at h
        cases r0 with
        | ret => exact h
        | cont => exact h
        | next σ2 => exact ih _ h
theorem gives_one {s : Check.Read.S} (h : Gives (stmt · M σ s) r) : Gives (stmts · M σ [s]) r := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 2, fun m hm => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h := h (m + 1) (by omega); dsimp only at h ⊢; rw [stmts, h]; cases r <;> simp [stmts]
theorem gives_end {s : S} (hr : ∀ σ1, r' ≠ .next σ1) (h : Gives (stmt · M σ s) r') {more : Code} : Gives (stmts · M σ (s :: more)) r' :=
  gives_stop (a := [s]) (b := more) hr (gives_one h)
theorem run_decl {n : String} {x : X} (h : Evals M σ x v) (hv : held v = some v) (hy : y ≠ "_") : Gives (stmt · M σ (.decl y n (some x))) (.next ((y, v) :: σ)) :=
  (Gives.map (k := fun v => Ctl.next ((y, v) :: σ)) (h.bind (k := fun _ => held) (.const hv))).succ fun _ => by
    rw [stmt]; simp only [mentions_no hy, hy, Bool.false_eq_true, ite_false]
theorem run_if {x : X} {a b : List S} {tt : Bool} (h : Evals M σ x (.bool tt)) (h' : Gives (stmts · M σ (if tt then a else b)) r') :
    Gives (stmt · M σ (.ifS x a b)) (Ctl.leave σ r') := by
  have hx : ∀ e ts z, x ≠ .isA e ts (some z) := by
    rintro e ts z rfl
    obtain ⟨n, h⟩ := h
    have := h (n + 1) (by omega); simp [eval] at this
  refine (h.bind (k := fun n v => match v with
      | .bool true => (stmts n M σ a).map (Ctl.leave σ) | .bool false => (stmts n M σ b).map (Ctl.leave σ) | _ => none) ?_).succ fun n => ?_
  · cases tt; exact Gives.map h'; exact Gives.map h'
  · rw [stmt.eq_def]; dsimp only
    cases x with
    | isA e ts z => cases z with | none => rfl | some z => exact absurd rfl (hx e ts z)
    | _ => rfl
theorem run_is {x : X} {ts : List String} {a b : List S} {is : Bool} (h : Evals M σ x u) (hi : isOf u ts = some is)
    (h' : Gives (stmts · M ((y, if is then u else .unset) :: σ) (if is then a else b)) r') : Gives (stmt · M σ (.ifS (.isA x ts (some y)) a b)) (Ctl.leave σ r') := by
  refine (h.bind (k := fun n v => (isOf v ts).bind fun is =>
      if is then (stmts n M ((y, v) :: σ) a).map (Ctl.leave σ) else (stmts n M ((y, .unset) :: σ) b).map (Ctl.leave σ)) ?_).succ fun n => by rw [stmt]
  rw [hi]; cases is; exact Gives.map h'; exact Gives.map h'
theorem run_block {a : List S} (h : Gives (stmts · M σ a) r') : Gives (stmt · M σ (.block a)) (Ctl.leave σ r') :=
  (Gives.map h).succ fun _ => by rw [stmt]
theorem run_blank {n : String} {x : X} (h : Evals M σ x v) (hv : held v = some v) : Gives (stmt · M σ (.decl "_" n (some x))) (.next σ) := by
  cases hm : mentions σ "_" x with
  | true => exact (Gives.const rfl).succ fun _ => by rw [stmt]; simp only [hm, ite_true]
  | false => exact (Gives.map (k := fun _ => Ctl.next σ) (h.bind (k := fun _ => held) (.const hv))).succ fun _ => by rw [stmt]; simp only [hm, Bool.false_eq_true, ite_false, ite_true]
theorem run_mention {n : String} (h : (σ.lookup y).isSome) : Gives (stmt · M σ (.decl "_" n (some (.id y)))) (.next σ) :=
  (Gives.const rfl).succ fun _ => by rw [stmt]; simp only [Model.mentions, h, beq_self_eq_true, Bool.and_true, ite_true]
theorem run_empty {n : String} : Gives (stmt · M σ (.decl y n none)) (.next ((y, .unset) :: σ)) := (Gives.const rfl).succ fun _ => by rw [stmt]
theorem run_set {x : X} (h : Evals M σ x v) (hv : held v = some v) (hy : (σ.lookup y).isSome) : Gives (stmt · M σ (.set y x)) (.next (Model.set σ y v)) :=
  (Gives.bind (h.bind (k := fun _ => held) (.const hv)) (k := fun _ v => if (σ.lookup y).isSome then some (.next (Model.set σ y v)) else none) (.const (by rw [hy]; rfl))).succ
    fun _ => by rw [stmt]
theorem run_ret {x : X} (h : Evals M σ x v) (hv : held v = some v) : Gives (stmt · M σ (.ret x)) (.ret v) :=
  (Gives.map (k := Ctl.ret) (h.bind (k := fun _ => held) (.const hv))).succ fun _ => by rw [stmt]
theorem id_value (h : Evals M σ (.id y) v) (hy : (σ.lookup y).isSome) : σ.lookup y = some v := by
  obtain ⟨n, h⟩ := h
  have := h (n + 1) (by omega)
  obtain ⟨v', hv⟩ := Option.isSome_iff_exists.1 hy
  simp only [eval, hv] at this
  rw [hv]; unfold held at this; split at this <;> simp_all
theorem Skip.names {m} (h : Skip y m σ σ') : ∃ A B : List String, σ.map (·.1) = A ++ y :: B ∧ σ'.map (·.1) = A ++ B ∧ B.length = m := by
  induction h with
  | here h => exact ⟨[], _, rfl, rfl, by simpa using h⟩
  | @cons p _ _ _ ih => obtain ⟨A, B, a, b, d⟩ := ih; exact ⟨p.1 :: A, B, by simp [a], by simp [b], d⟩

/-! ## What is known -/

theorem data_w (h : c.w = W) (t : Ty) : c.data t = W.data t := by rw [← h]; cases t <;> rfl
theorem keeps_eq {p : Option Code} (h : (p >>= keeps y) = some ss) : p = some ss ∧ putsS y ss = false := by
  obtain ⟨a, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  unfold keeps at h2; split at h2; cases h2
  rename_i hp; cases h2; exact ⟨h1, by simpa using hp⟩
theorem is_ctor (hW : W.ok = true) (hv : Same W t w v) (hd : W.data t = some d) (hu : d.shape = .union) (hi : Is d k w) : isOf v [W.ctor d k] = some true := by
  obtain ⟨k', fs, js, vs, _, _, _, rfl, h3⟩ := is_union hW hv hd (plain_of hW hd (by rw [hu]; nofun)) hu
  have := (h3 k).1 hi; subst this
  simp [isOf]

end Leanto.Backend.Go.Tree
