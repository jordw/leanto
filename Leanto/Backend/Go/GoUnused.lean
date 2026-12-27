import Leanto.Backend.Go.GoStmts
import Leanto.Backend.Go.GoEvals
/-!
# Variables that nothing uses

Go refuses a variable that nothing uses, so none is written. Statements that don't mention one do the same without it.
-/
namespace Leanto.Backend.Go.Tree
open Check.Read Model

/-- `σ'` is `σ` without one `y`, below which there are `m` variables. -/
inductive Skip (y : String) (m : Nat) : Model.Env → Model.Env → Prop where
  | here {v} {σ : Model.Env} : σ.length = m → Skip y m ((y, v) :: σ) σ
  | cons {p} {σ σ' : Model.Env} : Skip y m σ σ' → Skip y m (p :: σ) (p :: σ')

variable {y : String} {m : Nat} {M : Module} {σ σ' σ1 σ1' : Model.Env}
theorem Skip.length (h : Skip y m σ σ') : σ.length = σ'.length + 1 ∧ m ≤ σ'.length := by
  induction h with
  | here h => simp [h]
  | cons _ ih => simp; omega
theorem Skip.lookup (h : Skip y m σ σ') {z} (hz : z ≠ y) : σ.lookup z = σ'.lookup z := by
  induction h with
  | here => simp only [List.lookup, beq_eq_false_iff_ne.2 hz]
  | cons _ ih => simp only [List.lookup, ih]
theorem Skip.mentions (h : Skip y m σ σ') {x e} (hu : uses y e = false) : Model.mentions σ x e = Model.mentions σ' x e := by
  cases e with
  | id z => simp only [uses, beq_eq_false_iff_ne] at hu; simp only [Model.mentions, h.lookup hu]
  | _ => rfl
theorem set_length {z v} : ∀ {σ : Model.Env}, (Model.set σ z v).length = σ.length
  | [] => rfl
  | p :: σ => by unfold Model.set; split <;> simp [set_length (σ := σ)]
theorem Skip.set (h : Skip y m σ σ') {z v} (hz : z ≠ y) : Skip y m (Model.set σ z v) (Model.set σ' z v) := by
  induction h with
  | here h =>
    rw [Model.set, ite_eq_right (Ne.symm hz)]
    exact .here (set_length.trans h)
  | @cons p _ _ h ih =>
    unfold Model.set; split
    · exact .cons h
    · exact .cons ih
theorem Skip.drop (h : Skip y m σ1 σ1') : ∀ {k}, k + m < σ1.length → Skip y m (σ1.drop k) (σ1'.drop k) := by
  induction h with
  | here h =>
    intro k hk; simp at hk
    obtain rfl : k = 0 := by omega
    exact .here h
  | cons h ih =>
    intro k hk
    cases k with
    | zero => exact .cons h
    | succ k => exact ih (by simp at hk; omega)
theorem Skip.pop (h : Skip y m σ σ') (h1 : Skip y m σ1 σ1') : Skip y m (Model.pop σ σ1) (Model.pop σ' σ1') := by
  have a := h.length; have b := h1.length
  unfold Model.pop
  rw [show σ1'.length - σ'.length = σ1.length - σ.length by omega]
  exact h1.drop (by omega)

/-- The same end, but for the `y`. -/
inductive Ends (y : String) (m : Nat) : Option Ctl → Option Ctl → Prop where
  | none : Ends y m Option.none Option.none
  | ret {v : Val} : Ends y m (some (.ret v)) (some (.ret v))
  | next {σ σ' : Model.Env} : Skip y m σ σ' → Ends y m (some (.next σ)) (some (.next σ'))
  | cont {σ σ' : Model.Env} : Skip y m σ σ' → Ends y m (some (.cont σ)) (some (.cont σ'))
theorem Ends.leave (h : Skip y m σ σ') {a b} (he : Ends y m a b) : Ends y m (a.map (Ctl.leave σ)) (b.map (Ctl.leave σ')) := by
  cases he with
  | none => exact .none
  | ret => exact .ret
  | next h1 => exact .next (h.pop h1)
  | cont h1 => exact .cont (h.pop h1)

theorem case_uses {v : Val} : ∀ {cs d b}, caseOf v cs d = some b → usesC y cs = false → putsC y cs = false → (∀ d', d = some d' → usesS y d' = false ∧ putsS y d' = false) →
    usesS y b = false ∧ putsS y b = false
  | [], d, b, h, _, _, hd => hd b h
  | (ls, z, b') :: cs, d, b, h, hu, hp, hd => by
    simp only [usesC, putsC, Bool.or_eq_false_iff] at hu hp
    unfold caseOf at h
    obtain ⟨is, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h; exact ⟨hu.1, hp.1⟩
    · exact case_uses h hu.2 hp.2 hd

/-- What running with fuel `n` does without the `y`. -/
structure Without (y : String) (m : Nat) (M : Module) (n : Nat) : Prop where
  ev : ∀ {σ σ' : Model.Env} {x}, Skip y m σ σ' → uses y x = false → eval n M σ x = eval n M σ' x
  evs : ∀ {σ σ' : Model.Env} {xs}, Skip y m σ σ' → usesL y xs = false → evals n M σ xs = evals n M σ' xs
  sts : ∀ {σ σ' : Model.Env} {ss}, Skip y m σ σ' → usesS y ss = false → putsS y ss = false → Ends y m (stmts n M σ ss) (stmts n M σ' ss)
  st : ∀ {σ σ' : Model.Env} {s}, Skip y m σ σ' → uses1 y s = false → puts1 y s = false → Ends y m (stmt n M σ s) (stmt n M σ' s)
  lp : ∀ {σ σ' : Model.Env} {b}, Skip y m σ σ' → usesS y b = false → putsS y b = false → loop n M σ b = loop n M σ' b
theorem usesF_eq : ∀ {fs : List (String × X)}, usesF y fs = usesL y (fs.map (·.2))
  | [] => rfl
  | (_, e) :: fs => by simp only [usesF, List.map_cons, usesL, usesF_eq (fs := fs)]
theorem without : ∀ n, Without y m M n
  | 0 => ⟨fun _ _ => by simp [eval], fun _ _ => by simp [evals], fun _ _ _ => by simp only [stmts]; exact .none, fun _ _ _ => by simp only [stmt]; exact .none,
      fun _ _ _ => by simp [loop]⟩
  | n + 1 => by
    have ih := without n
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro σ σ' x h hu
      rw [eval.eq_def, eval.eq_def]; dsimp only
      cases x with
      | id z => simp only [uses, beq_eq_false_iff_ne] at hu; dsimp only; rw [h.lookup hu]
      | un o e =>
        simp only [uses] at hu; dsimp only; rw [ih.ev h hu]
      | bin o a b => simp only [uses, Bool.or_eq_false_iff] at hu; simp only [ih.ev h hu.1, ih.ev h hu.2]
      | mem e f => simp only [uses] at hu; simp only [ih.ev h hu]
      | idx a b => simp only [uses, Bool.or_eq_false_iff] at hu; simp only [ih.ev h hu.1, ih.ev h hu.2]
      | obj t fs => simp only [uses, usesF_eq] at hu; simp only [ih.evs h hu]
      | isA e ts z => simp only [uses] at hu; cases z <;> simp only [ih.ev h hu]
      | cast t e => simp only [uses] at hu; simp only [ih.ev h hu]
      | call f es =>
        simp only [uses, Bool.or_eq_false_iff] at hu
        cases f <;> try rfl
        · rename_i g
          have hg : g ≠ y := by have := hu.1; simpa [uses] using this
          have he := ih.evs h hu.2
          dsimp only; split
          · rename_i e
            have := hu.2; simp only [usesL, uses, Bool.or_false] at this
            rw [ih.ev h this]
          · rw [he, h.lookup hg]
        · have := hu.1; simp only [uses] at this
          have hk : ∀ g, askedBy es = some g → σ.lookup g = σ'.lookup g := fun g e => h.lookup (by
            unfold askedBy at e; split at e
            · cases e; have := hu.2; simpa [usesL, uses] using this
            · cases e)
          simp only [ih.ev h this, ih.evs h hu.2]
          cases ha : askedBy es with
          | none => rfl
          | some g => simp only [hk g ha]
      | _ => rfl
    · intro σ σ' xs h hu
      cases xs with
      | nil => simp [evals]
      | cons x xs => simp only [usesL, Bool.or_eq_false_iff] at hu; simp only [evals, ih.ev h hu.1, ih.evs h hu.2]
    · intro σ σ' ss h hu hp
      cases ss with
      | nil => simp only [stmts]; exact .next h
      | cons s ss =>
        simp only [usesS, putsS, Bool.or_eq_false_iff] at hu hp
        have h1 := ih.st h hu.1 hp.1
        simp only [stmts]
        generalize stmt n M σ s = a at h1
        generalize stmt n M σ' s = b at h1
        cases h1 with
        | none => exact .none
        | ret => exact .ret
        | cont h2 => exact .cont h2
        | next h2 => exact ih.sts h2 hu.2 hp.2
    · intro σ σ' s h hu hp
      -- the parts of a statement that are blocks
      have body : ∀ {ss}, usesS y ss = false → putsS y ss = false → Ends y m ((stmts n M σ ss).map (Ctl.leave σ)) ((stmts n M σ' ss).map (Ctl.leave σ')) :=
        fun a b => (ih.sts h a b).leave h
      have named : ∀ {p ss}, usesS y ss = false → putsS y ss = false → Ends y m ((stmts n M (p :: σ) ss).map (Ctl.leave σ)) ((stmts n M (p :: σ') ss).map (Ctl.leave σ')) :=
        fun a b => (ih.sts (.cons h) a b).leave h
      rw [stmt.eq_def, stmt.eq_def]; dsimp only
      cases s with
      | decl x t e =>
        cases e with
        | none => exact .next (.cons h)
        | some e =>
          simp only [uses1] at hu; dsimp only; rw [ih.ev h hu, h.mentions hu]
          split; exact .next h
          cases (eval n M σ' e).bind held with
          | none => exact .none
          | some v => simp only [Option.map_some]; split; exact .next h; exact .next (.cons h)
      | set x e =>
        simp only [uses1, puts1, beq_eq_false_iff_ne] at hu hp; dsimp only; rw [ih.ev h hu, h.lookup hp]
        cases (eval n M σ' e).bind held with
        | none => exact .none
        | some v => simp only [Option.bind_some]; split; exact .next (h.set hp); exact .none
      | setF x f e =>
        simp only [uses1, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hu; dsimp only; rw [ih.ev h hu.2, h.lookup hu.1]
        cases (eval n M σ' e).bind held with
        | none => exact .none
        | some v =>
          simp only [Option.bind_some]; split
          · split; exact .next (h.set hu.1); exact .none
          · exact .none
      | ret e =>
        simp only [uses1] at hu; dsimp only; rw [ih.ev h hu]
        cases (eval n M σ' e).bind held with
        | none => exact .none
        | some v => exact .ret
      | cont => exact .cont h
      | brk | whileS | setAt => exact .none
      | block b => simp only [uses1, puts1] at hu hp; exact body hu hp
      | ifS q a b =>
        simp only [uses1, puts1, Bool.or_eq_false_iff] at hu hp
        have plain : Ends y m ((eval n M σ q).bind fun v => match v with
            | .bool true => (stmts n M σ a).map (Ctl.leave σ) | .bool false => (stmts n M σ b).map (Ctl.leave σ) | _ => none)
            ((eval n M σ' q).bind fun v => match v with
            | .bool true => (stmts n M σ' a).map (Ctl.leave σ') | .bool false => (stmts n M σ' b).map (Ctl.leave σ') | _ => none) := by
          rw [ih.ev h hu.1.1]
          cases eval n M σ' q with
          | none => exact .none
          | some v =>
            simp only [Option.bind_some]; split
            · exact body hu.1.2 hp.1
            · exact body hu.2 hp.2
            · exact .none
        cases q with
        | isA e ts z =>
          cases z with
          | none => exact plain
          | some z =>
            have := hu.1.1; simp only [uses] at this
            dsimp only; rw [ih.ev h this]
            cases eval n M σ' e with
            | none => exact .none
            | some v =>
              simp only [Option.bind_some]
              cases isOf v ts with
              | none => exact .none
              | some is => cases is; exact named hu.2 hp.2; exact named hu.1.2 hp.1
        | _ => exact plain
      | switch e cs d =>
        have he : uses y e = false := by cases d <;> simp only [uses1, Bool.or_eq_false_iff] at hu; exact hu.1; exact hu.1.1
        dsimp only
        rw [ih.ev h he]
        cases eval n M σ' e with
        | none => exact .none
        | some v =>
          simp only [Option.bind_some]
          cases hc : caseOf v cs d with
          | none => exact .none
          | some b =>
            have := case_uses hc (y := y) (by cases d <;> simp only [uses1, Bool.or_eq_false_iff] at hu; exact hu.2; exact hu.1.2)
              (by cases d <;> simp only [puts1, Bool.or_eq_false_iff] at hp; exact hp; exact hp.1)
              (by rintro d' rfl; simp only [uses1, puts1, Bool.or_eq_false_iff] at hu hp; exact ⟨hu.2, hp.2⟩)
            exact body this.1 this.2
      | loop b =>
        simp only [uses1, puts1] at hu hp; dsimp only; rw [ih.lp h hu hp]
        cases loop n M σ' b; exact .none; exact .ret
      | run e => exact .none
    · intro σ σ' b h hu hp
      have h1 := (ih.sts h hu hp).leave h
      simp only [loop]
      generalize (stmts n M σ b).map (Ctl.leave σ) = a at h1
      generalize (stmts n M σ' b).map (Ctl.leave σ') = a' at h1
      cases h1 with
      | none => rfl
      | ret => rfl
      | next h2 => exact ih.lp h2 hu hp
      | cont h2 => exact ih.lp h2 hu hp

end Leanto.Backend.Go.Tree
