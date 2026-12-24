import Leanto.Backend.Rust.RustUnused
/-!
# An expression leaves the variables as they are

Those that it doesn't mention keep their values (`steady`). So names that nothing uses may go: `there`.
-/
namespace Leanto.Backend.Rust.Model
open Read
open Leanto.Backend.Rust.Tree (uses usesL usesF usesO usesE usesA usesB usesS uses1)

variable {D : List String} {σ σ1 σ2 ρ : Env}

/-- The variables among `D`. -/
def inn (D : List String) (σ : Env) : Env := σ.filter fun p => D.contains p.1
/-- `σ1` has the variables of `σ`, and those of `D` have their values. -/
structure Fr (D : List String) (σ σ1 : Env) : Prop where
  names : names σ1 = names σ
  inn : inn D σ1 = inn D σ
theorem Fr.refl : Fr D σ σ := ⟨rfl, rfl⟩
theorem Fr.trans (h : Fr D σ σ1) (h' : Fr D σ1 σ2) : Fr D σ σ2 := ⟨h'.1.trans h.1, h'.2.trans h.2⟩
theorem names_length (h : names σ1 = names σ) : σ1.length = σ.length := by have := congrArg List.length h; simpa [Model.names] using this
theorem inn_length : (inn D σ).length = ((names σ).filter fun x => D.contains x).length := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
    simp only [inn, names, List.filter_cons, List.map_cons] at ih ⊢
    split <;> simp only [List.length_cons, ih]
/-- The same, and maybe new variables before them. -/
def FrS (D : List String) (σ σ1 : Env) : Prop := Ext σ σ1 ∧ Fr D σ (pop σ σ1)
theorem pop_eq (h : names σ1 = names σ) : pop σ σ1 = σ1 := by simp [pop, names_length h]
theorem Fr.s (h : Fr D σ σ1) : FrS D σ σ1 := ⟨⟨[], h.1⟩, by rw [pop_eq h.1]; exact h⟩
theorem pop_pop {a : Env} : pop σ (pop (a ++ σ) σ1) = pop σ σ1 := by
  simp only [Model.pop, List.drop_drop, List.length_drop, List.length_append]; congr 1; omega
theorem FrS.tail {a : Env} (h : FrS D (a ++ σ) σ1) : FrS D σ σ1 := by
  refine ⟨Ext.append.trans h.1, ?_⟩
  rw [← pop_pop (a := a)]
  obtain ⟨h1, h2⟩ := h.2
  generalize pop (a ++ σ) σ1 = X at *
  have hX : X = X.take a.length ++ pop σ X := by
    have := names_length h1; simp only [List.length_append] at this
    rw [Model.pop, show X.length - σ.length = a.length by omega, List.take_append_drop]
  have hl : (pop σ X).length = σ.length := by
    have := names_length h1; simp only [List.length_append] at this; simp only [Model.pop, List.length_drop]; omega
  have e1 : names (pop σ X) = names σ := by
    have h1 := h1; rw [hX] at h1; simp only [Model.names, List.map_append] at h1 ⊢
    exact (List.append_inj' h1 (by simp [hl])).2
  refine ⟨e1, ?_⟩
  rw [hX] at h2; simp only [Model.inn, List.filter_append] at h2
  exact (List.append_inj' h2 (by have := @inn_length D (pop σ X); rw [e1, ← inn_length] at this; exact this)).2
theorem FrS.trans (h : Fr D σ σ1) (h' : FrS D σ1 σ2) : FrS D σ σ2 := by
  refine ⟨Ext.trans ⟨[], h.1⟩ h'.1, ?_⟩
  have : pop σ σ2 = pop σ1 σ2 := by simp only [Model.pop, names_length h.1]
  rw [this]; exact h.trans h'.2
theorem Fr.set {x v} (hx : D.contains x = false) : ∀ {σ : Env}, Fr D σ (set σ x v)
  | [] => .refl
  | (y, w) :: σ => by
    have ih := Fr.set (v := v) hx (σ := σ)
    refine ⟨names_set, ?_⟩
    by_cases e : y = x
    · subst e; simp only [set_eq, Model.inn, List.filter_cons, hx, Bool.false_eq_true, ite_false]
    · have := ih.2; simp only [Model.inn] at this; simp only [set_ne e, Model.inn, List.filter_cons, this]

/-- What gives a value leaves the variables as they are. -/
def Kept (D : List String) (σ : Env) (a : Option Ctl) : Prop := ∀ v σ1, a = some (.val v σ1) → Fr D σ σ1
def KeptS (D : List String) (σ : Env) (a : Option Ctl) : Prop := ∀ v σ1, a = some (.val v σ1) → FrS D σ σ1
theorem Kept.none : Kept D σ Option.none := nofun
theorem Kept.val {v} : Kept D σ (some (.val v σ)) := fun _ _ e => by cases e; exact .refl
theorem Kept.one {o : Option Val} : Kept D σ (o.map (Ctl.val · σ)) := by cases o with | none => exact .none | some => exact .val
theorem Kept.next {a} {f : Val → Env → Option Ctl} (h : Kept D σ a) (hf : ∀ v ρ, Fr D σ ρ → Kept D ρ (f v ρ)) : Kept D σ (next a f) := by
  intro v σ1 e
  cases a with
  | none => cases e
  | some c => cases c with
    | val u ρ => exact (h _ _ rfl).trans (hf u ρ (h _ _ rfl) _ _ e)
    | ret | cont => cases e
theorem KeptS.next {a} {f : Val → Env → Option Ctl} (h : Kept D σ a) (hf : ∀ v ρ, Fr D σ ρ → KeptS D ρ (f v ρ)) : KeptS D σ (next a f) := by
  intro v σ1 e
  cases a with
  | none => cases e
  | some c => cases c with
    | val u ρ => exact .trans (h _ _ rfl) (hf u ρ (h _ _ rfl) _ _ e)
    | ret | cont => cases e
theorem Kept.leave {a} (h : KeptS D σ a) : Kept D σ (a.map (·.leave σ)) := by
  intro v σ1 e
  cases a with
  | none => cases e
  | some c => cases c with
    | val u ρ => cases e; exact (h _ _ rfl).2
    | ret | cont => cases e
def KeptL (D : List String) (σ : Env) (a : Option (List Val × Env)) : Prop := ∀ vs σ1, a = some (vs, σ1) → Fr D σ σ1
theorem Kept.bind {a} {f : List Val × Env → Option Ctl} (h : KeptL D σ a) (hf : ∀ vs ρ, Fr D σ ρ → Kept D ρ (f (vs, ρ))) : Kept D σ (a.bind f) := by
  intro v σ1 e
  cases a with
  | none => cases e
  | some c => exact (h _ _ rfl).trans (hf c.1 c.2 (h _ _ rfl) _ _ e)

structure Steady (D : List String) (M : Module) (n : Nat) : Prop where
  eval : ∀ σ e, Free D (uses · e) → Kept D σ (eval n M σ e)
  evals : ∀ σ es, Free D (usesL · es) → KeptL D σ (evals n M σ es)
  block : ∀ σ b, Free D (usesB · b) → Kept D σ (block n M σ b)
  stmts : ∀ σ ss e, Free D (usesS · ss) → Free D (usesO · e) → KeptS D σ (stmts n M σ ss e)

theorem steady (M : Module) (n : Nat) : Steady D M n := by
  induction n with
  | zero => constructor <;> intros <;> first | exact fun _ _ h => absurd h (by simp [eval, block, stmts]) | exact fun _ _ h => absurd h (by simp [evals])
  | succ n ih =>
    constructor
    · intro σ e hf
      cases e with
      | path p =>
        simp only [eval]
        match p with
        | [x] => dsimp only; split; exact .val; exact .one
        | [] | _ :: _ :: _ => exact .one
      | int k w => simp only [eval]; split; exact .val; split; exact .val; exact .none
      | chr | str => simp only [eval]; exact .val
      | unreachable => simp only [eval]; exact .none
      | cont => simp only [eval]; exact nofun
      | un o e => simp only [uses] at hf; simp only [eval]; exact .next (ih.eval _ _ hf) fun _ _ _ => .one
      | cast e t => simp only [uses] at hf; simp only [eval]; exact .next (ih.eval _ _ hf) fun _ _ _ => .one
      | field e f => simp only [uses] at hf; simp only [eval]; exact .next (ih.eval _ _ hf) fun _ _ _ => .one
      | bin o a b =>
        simp only [uses] at hf; rw [Free.or] at hf; simp only [eval]
        refine .next (ih.eval _ _ hf.1) fun v ρ _ => ?_
        try dsimp only
        split
        · split
          · exact ih.eval _ _ hf.2
          · exact .val
          · exact .none
        · split
          · split
            · exact ih.eval _ _ hf.2
            · exact .val
            · exact .none
          · exact .next (ih.eval _ _ hf.2) fun _ _ _ => .one
      | method e m es =>
        simp only [uses] at hf; rw [Free.or] at hf; simp only [eval]
        exact .next (ih.eval _ _ hf.1) fun v ρ _ => .bind (ih.evals _ _ hf.2) fun _ _ _ => .one
      | index a i =>
        simp only [uses] at hf; rw [Free.or] at hf; simp only [eval]
        refine .next (ih.eval _ _ hf.1) fun v ρ _ => .next (ih.eval _ _ hf.2) fun _ _ _ => ?_
        try dsimp only
        split
        · exact .one
        · exact .none
      | tuple es =>
        simp only [uses] at hf; simp only [eval]
        exact .bind (ih.evals _ _ hf) fun _ _ _ => .val
      | struct p fs base =>
        simp only [uses] at hf; rw [Free.or] at hf; simp only [eval]
        refine .bind (ih.evals _ _ (fields_free hf.1)) fun _ _ _ => ?_
        cases base with
        | none => exact .val
        | some b =>
          have hb := hf.2; simp only [usesO] at hb
          refine .next (ih.eval _ _ hb) fun v _ _ => ?_
          cases v <;> first | exact .none | skip
          dsimp only; split
          · exact .val
          · exact .none
      | call f es =>
        simp only [uses] at hf; rw [Free.or] at hf; simp only [eval]
        refine .bind (ih.evals _ _ hf.2) fun _ _ _ => ?_
        try dsimp only
        split
        · split
          · exact .one
          · exact .none
          · split <;> exact .one
        · exact .one
        · exact .none
      | isMatch e ps =>
        simp only [uses] at hf; simp only [eval]
        refine .next (ih.eval _ _ hf) fun v _ _ => ?_
        cases anyPat v ps with | none => exact .none | some r => exact .val
      | ifE q a b =>
        simp only [uses] at hf; rw [Free.or, Free.or] at hf; simp only [eval]
        refine .next (ih.eval _ _ hf.1.1) fun v _ _ => ?_
        split
        · exact ih.block _ _ hf.1.2
        · cases b with
          | none => exact .val
          | some b => have hb := hf.2; simp only [usesE] at hb; exact ih.block _ _ hb
        · exact .none
      | ifLet p e a b =>
        simp only [uses] at hf; rw [Free.or, Free.or] at hf; simp only [eval]
        refine .next (ih.eval _ _ hf.1.1) fun v _ _ => ?_
        cases Pat.run v p with
        | none => exact .none
        | some r => cases r with
          | some new => exact .leave fun v σ1 e => FrS.tail (ih.block _ _ hf.1.2 v σ1 e).s
          | none => cases b with
            | none => exact .val
            | some b => have hb := hf.2; simp only [usesE] at hb; exact ih.block _ _ hb
      | matchE e as =>
        simp only [uses] at hf; rw [Free.or] at hf; simp only [eval]
        refine .next (ih.eval _ _ hf.1) fun v _ _ => ?_
        cases ha : armOf v as with
        | none => exact .none
        | some r => exact .leave fun v σ1 e => FrS.tail (ih.eval _ _ (arm_free ha hf.2) v σ1 e).s
      | block b => simp only [uses] at hf; simp only [eval]; exact ih.block _ _ hf
      | ret e =>
        simp only [uses] at hf; simp only [eval]
        exact .next (ih.eval _ _ hf) fun _ _ _ => nofun
    · intro σ es hf vs ρ hr
      cases es with
      | nil => simp only [evals] at hr; cases hr; exact .refl
      | cons e es =>
        simp only [usesL] at hf; rw [Free.or] at hf
        simp only [evals] at hr
        cases hc : Model.eval n M σ e with
        | none => rw [hc] at hr; cases hr
        | some c =>
          rw [hc] at hr
          cases c with
          | val =>
            dsimp only at hr
            simp only [Option.map_eq_some_iff] at hr
            obtain ⟨⟨vs', ρ2⟩, hs, e⟩ := hr
            cases e
            exact (ih.eval _ _ hf.1 _ _ hc).trans (ih.evals _ _ hf.2 _ _ hs)
          | ret | cont => cases hr
    · intro σ b hf
      cases b with | mk ss e =>
      simp only [usesB] at hf; rw [Free.or] at hf
      simp only [Model.block]; exact .leave (ih.stmts _ _ _ hf.1 hf.2)
    · intro σ ss e hf he
      cases ss with
      | nil =>
        simp only [Model.stmts]
        cases e with
        | none => exact fun v σ1 e => (Kept.val v σ1 e).s
        | some e => simp only [usesO] at he; exact fun v σ1 h => (ih.eval _ _ he v σ1 h).s
      | cons s ss =>
        simp only [usesS] at hf; rw [Free.or] at hf
        cases s with
        | letS x t e => cases e with
          | none => simp only [Model.stmts]; exact fun v σ1 h => FrS.tail (a := [_]) (ih.stmts _ _ _ hf.2 he v σ1 h)
          | some e =>
            have h1 := hf.1; simp only [uses1, usesO] at h1
            simp only [Model.stmts]
            refine .next (ih.eval _ _ h1) fun v _ _ => ?_
            cases typed t v with
            | none => exact nofun
            | some v => exact fun v' σ1 h => FrS.tail (a := [_]) (ih.stmts _ _ _ hf.2 he v' σ1 h)
        | letElse p e b =>
          have h1 := hf.1; simp only [uses1] at h1; rw [Free.or] at h1
          simp only [Model.stmts]
          refine .next (ih.eval _ _ h1.1) fun v _ _ => ?_
          cases Pat.run v p with
          | none => exact nofun
          | some r => cases r with
            | some new => exact fun v' σ1 h => FrS.tail (ih.stmts _ _ _ hf.2 he v' σ1 h)
            | none =>
              intro v' σ1 h
              dsimp only [Option.bind] at h
              split at h
              · cases h
              · rename_i hn; exact absurd h (hn _ _)
        | assign x e =>
          have h1 := hf.1; simp only [uses1] at h1; rw [Free.or] at h1
          have hx := free_not h1.1
          simp only [Model.stmts]
          refine .next (ih.eval _ _ h1.2) fun v _ _ => ?_
          try dsimp only
          split
          · exact fun v' σ1 h => .trans (.set hx) (ih.stmts _ _ _ hf.2 he v' σ1 h)
          · exact nofun
        | run e =>
          have h1 := hf.1; simp only [uses1] at h1
          simp only [Model.stmts]
          exact .next (ih.eval _ _ h1) fun _ _ _ => ih.stmts _ _ _ hf.2 he

/-! ## Names that aren't there -/

theorem both_parts : ∀ {σ σ1 : Env}, names σ1 = names σ → keep D σ1 = keep D σ → inn D σ1 = inn D σ → σ1 = σ
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp [names] at h
  | _ :: _, [], h, _, _ => by simp [names] at h
  | (x, v) :: σ, (y, w) :: σ1, h, h1, h2 => by
    simp only [names, List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases e : D.contains y
    · simp only [keep, List.filter_cons, e, Bool.not_false, ite_true, List.cons.injEq] at h1
      simp only [inn, List.filter_cons, e, Bool.false_eq_true, ite_false] at h2
      rw [h1.1, both_parts h h1.2 h2]
    · simp only [keep, List.filter_cons, e, Bool.not_true, Bool.false_eq_true, ite_false] at h1
      simp only [inn, List.filter_cons, e, ite_true, List.cons.injEq] at h2
      rw [h2.1, both_parts h h1 h2.2]
/-- What gives a value among some variables gives it among others that differ in what it doesn't mention. -/
theorem there {M : Module} {e v n} (hf : Free D (uses · e)) (rel : Rel D σ σ1) (h : eval n M σ e = some (.val v σ)) : eval n M σ1 e = some (.val v σ1) := by
  obtain ⟨r, h1, ha⟩ := (blind M n).eval _ _ e rel hf _ h
  cases ha with | @val _ _ σ2 ha =>
  have hF := (steady M n).eval σ1 e hf _ _ h1
  rw [h1, both_parts hF.1 (ha.rel.symm.trans rel) hF.2]
end Leanto.Backend.Rust.Model
