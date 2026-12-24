import Leanto.Backend.Rust.RustTree
/-!
# Names that nobody mentions

A pattern names only the fields that are used. What code gives doesn't depend on variables that it doesn't mention (`uses`):
`Rel D σ σ'` says that `σ` and `σ'` are the same but for those in `D`.
-/
namespace Leanto.Backend.Rust.Model
open Read
open Leanto.Backend.Rust.Tree (uses usesL usesF usesO usesE usesA usesB usesS uses1)

def keep (D : List String) (σ : Env) : Env := σ.filter fun p => !D.contains p.1
def Rel (D : List String) (σ σ' : Env) : Prop := keep D σ = keep D σ'

variable {D : List String} {σ σ' ρ ρ' : Env}
theorem Rel.refl : Rel D σ σ := rfl
theorem Rel.append {a b : Env} (h : Rel D a b) (h' : Rel D σ σ') : Rel D (a ++ σ) (b ++ σ') := by
  simp only [Rel, keep, List.filter_append] at *; rw [h, h']
theorem Rel.cons {p} (h : Rel D σ σ') : Rel D (p :: σ) (p :: σ') := Rel.append (a := [p]) (b := [p]) rfl h
theorem keep_lookup {x} (hx : D.contains x = false) : ∀ {σ : Env}, (keep D σ).lookup x = σ.lookup x
  | [] => rfl
  | (y, v) :: σ => by
    unfold keep; rw [List.filter_cons]; split
    · simp only [List.lookup]; split
      · rfl
      · exact keep_lookup hx
    · rename_i h
      have : (x == y) = false := by
        simp only [beq_eq_false_iff_ne]; rintro rfl; rw [hx] at h; exact h rfl
      simp only [List.lookup, this]; exact keep_lookup hx
theorem Rel.lookup (h : Rel D σ σ') {x} (hx : D.contains x = false) : σ.lookup x = σ'.lookup x := by
  rw [← keep_lookup hx, h, keep_lookup hx]
theorem set_ne {x y : String} {v w} (h : y ≠ x) : set ((y, w) :: σ) x v = (y, w) :: set σ x v := by rw [Model.set.eq_def]; exact ite_eq_right h
theorem set_eq {x : String} {v w} : set ((x, w) :: σ) x v = (x, v) :: σ := by rw [Model.set.eq_def]; exact ite_eq_left rfl
theorem keep_set {x v} (hx : D.contains x = false) : ∀ {σ : Env}, keep D (set σ x v) = set (keep D σ) x v
  | [] => rfl
  | (y, w) :: σ => by
    have ih := keep_set (v := v) hx (σ := σ)
    unfold keep at ih ⊢
    by_cases e : y = x
    · subst e; simp only [set_eq, List.filter_cons, hx, Bool.not_false, ite_true]
    · simp only [set_ne e, List.filter_cons]; split
      · rw [ih, set_ne e]
      · exact ih
theorem Rel.set (h : Rel D σ σ') {x v} (hx : D.contains x = false) : Rel D (set σ x v) (set σ' x v) := by
  unfold Rel; rw [keep_set hx, keep_set hx, h]

/-! ## Runs -/

def names (σ : Env) : List String := σ.map (·.1)
/-- `σ1` has the variables of `σ`, and maybe new ones. -/
def Ext (σ σ1 : Env) : Prop := ∃ E, names σ1 = E ++ names σ
theorem Ext.refl : Ext σ σ := ⟨[], rfl⟩
theorem Ext.trans {a b c : Env} (h : Ext a b) (h' : Ext b c) : Ext a c := by
  obtain ⟨E, h⟩ := h; obtain ⟨F, h'⟩ := h'; exact ⟨F ++ E, by rw [h', h, List.append_assoc]⟩
theorem Ext.append {a : Env} : Ext σ (a ++ σ) := ⟨names a, by simp [names]⟩
theorem names_set {x v} : ∀ {σ : Env}, names (set σ x v) = names σ
  | [] => rfl
  | (y, w) :: σ => by
    unfold set; split
    · rename_i e; subst e; rfl
    · have ih := names_set (x := x) (v := v) (σ := σ)
      simp only [names, List.map_cons] at ih ⊢; rw [ih]
theorem Ext.set {x v} : Ext σ (set σ x v) := ⟨[], names_set⟩
theorem names_pop {σ1} (h : Ext σ σ1) : names (pop σ σ1) = names σ := by
  obtain ⟨E, h⟩ := h
  have hl := congrArg List.length h
  simp only [names, List.length_append, List.length_map] at hl
  simp only [names, pop, List.map_drop] at h ⊢
  rw [h, show σ1.length - σ.length = E.length by omega, List.drop_left]
theorem Ext.pop {σ1} (h : Ext σ σ1) : Ext σ (pop σ σ1) := ⟨[], names_pop h⟩
theorem keep_length {σ : Env} : (keep D σ).length = ((names σ).filter fun x => !D.contains x).length := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
    simp only [keep, names, List.filter_cons, List.map_cons] at ih ⊢
    split <;> simp only [List.length_cons, ih]
theorem Rel.pop {σ1 σ1'} (h : Rel D σ σ') (h1 : Rel D σ1 σ1') (e : Ext σ σ1) (e' : Ext σ' σ1') : Rel D (pop σ σ1) (pop σ' σ1') := by
  have hl : (keep D (Model.pop σ σ1)).length = (keep D (Model.pop σ' σ1')).length := by
    rw [keep_length, keep_length, names_pop e, names_pop e', ← keep_length, ← keep_length, h]
  unfold Rel at h1 ⊢
  rw [← List.take_append_drop (σ1.length - σ.length) σ1, ← List.take_append_drop (σ1'.length - σ'.length) σ1'] at h1
  simp only [keep, List.filter_append] at h1
  exact (List.append_inj' h1 hl).2

/-- The variables after a run and after the other. -/
structure After (D : List String) (σ σ' σ1 σ1' : Env) : Prop where
  rel : Rel D σ1 σ1'
  ext : Ext σ σ1
  ext' : Ext σ' σ1'
theorem After.refl (h : Rel D σ σ') : After D σ σ' σ σ' := ⟨h, .refl, .refl⟩
theorem After.trans {σ1 σ1' σ2 σ2'} (h : After D σ σ' σ1 σ1') (h2 : After D σ1 σ1' σ2 σ2') : After D σ σ' σ2 σ2' :=
  ⟨h2.rel, h.ext.trans h2.ext, h.ext'.trans h2.ext'⟩
theorem After.pop {σ1 σ1'} (h : Rel D σ σ') (a : After D σ σ' σ1 σ1') : After D σ σ' (pop σ σ1) (pop σ' σ1') :=
  ⟨h.pop a.rel a.ext a.ext', a.ext.pop, a.ext'.pop⟩
/-- What comes of one run and of the other. -/
inductive Alike (L : List String) (a a' : Env) : Ctl → Ctl → Prop where
  | val {v b b'} : After L a a' b b' → Alike L a a' (.val v b) (.val v b')
  | ret {v} : Alike L a a' (.ret v) (.ret v)
  | cont {b b'} : After L a a' b b' → Alike L a a' (.cont b) (.cont b')
/-- `a` gives nothing, or what `b` does. -/
def Sim (D : List String) (σ σ' : Env) (a b : Option Ctl) : Prop := ∀ r, a = some r → ∃ r', b = some r' ∧ Alike D σ σ' r r'
theorem Sim.none {b} : Sim D σ σ' Option.none b := nofun
theorem Sim.val {v} (h : After D σ σ' ρ ρ') : Sim D σ σ' (some (.val v ρ)) (some (.val v ρ')) := fun _ e => by cases e; exact ⟨_, rfl, .val h⟩
theorem Sim.one {o : Option Val} (h : After D σ σ' ρ ρ') : Sim D σ σ' (o.map (Ctl.val · ρ)) (o.map (Ctl.val · ρ')) := by
  cases o with | none => exact .none | some v => exact .val h
theorem Sim.trans {a b σ1 σ1'} (h : After D σ σ' σ1 σ1') (s : Sim D σ1 σ1' a b) : Sim D σ σ' a b := fun r e => by
  obtain ⟨r', e', h'⟩ := s r e
  refine ⟨r', e', ?_⟩
  cases h' with
  | val h' => exact .val (h.trans h') | ret => exact .ret | cont h' => exact .cont (h.trans h')
theorem Sim.next {a b} {f g : Val → Env → Option Ctl} (h : Sim D σ σ' a b) (hk : ∀ v ρ ρ', After D σ σ' ρ ρ' → Sim D ρ ρ' (f v ρ) (g v ρ')) :
    Sim D σ σ' (next a f) (next b g) := by
  intro r hr
  cases a with
  | none => cases hr
  | some c =>
    obtain ⟨c', rfl, ha⟩ := h c rfl
    cases ha with
    | val ha => exact Sim.trans ha (hk _ _ _ ha) _ hr
    | ret => cases hr; exact ⟨_, rfl, .ret⟩
    | cont ha => cases hr; exact ⟨_, rfl, .cont ha⟩
theorem Sim.leave {a b σ1 σ1'} (h0 : Rel D σ σ') (h : After D σ σ' σ1 σ1') (s : Sim D σ1 σ1' a b) : Sim D σ σ' (a.map (·.leave σ)) (b.map (·.leave σ')) := by
  intro r hr
  cases a with
  | none => cases hr
  | some c =>
    cases hr
    obtain ⟨c', rfl, h'⟩ := Sim.trans h s c rfl
    refine ⟨_, rfl, ?_⟩
    cases h' with
    | val h => exact .val (h.pop h0) | ret => exact .ret | cont h => exact .cont (h.pop h0)
def SimL (D : List String) (σ σ' : Env) (a b : Option (List Val × Env)) : Prop := ∀ vs ρ, a = some (vs, ρ) → ∃ ρ', b = some (vs, ρ') ∧ After D σ σ' ρ ρ'
theorem Sim.bind {a b} {f g : List Val × Env → Option Ctl} (h : SimL D σ σ' a b) (hk : ∀ vs ρ ρ', After D σ σ' ρ ρ' → Sim D ρ ρ' (f (vs, ρ)) (g (vs, ρ'))) :
    Sim D σ σ' (a.bind f) (b.bind g) := by
  intro r hr
  cases a with
  | none => cases hr
  | some c => obtain ⟨vs, ρ⟩ := c; obtain ⟨ρ', rfl, ha⟩ := h vs ρ rfl; exact Sim.trans ha (hk _ _ _ ha) _ hr

/-- None of `D` is mentioned. -/
def Free (D : List String) (u : String → Bool) : Prop := ∀ x, D.contains x = true → u x = false
theorem Free.or {a b : String → Bool} : Free D (fun x => a x || b x) ↔ Free D a ∧ Free D b := by
  simp only [Free, Bool.or_eq_false_iff]; exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
theorem free_not {x} (h : Free D fun y => x == y) : D.contains x = false := by
  cases e : D.contains x
  · rfl
  · have := h x e; simp at this

structure Blind (D : List String) (M : Module) (n : Nat) : Prop where
  eval : ∀ σ σ' e, Rel D σ σ' → Free D (uses · e) → Sim D σ σ' (eval n M σ e) (eval n M σ' e)
  evals : ∀ σ σ' es, Rel D σ σ' → Free D (usesL · es) → SimL D σ σ' (evals n M σ es) (evals n M σ' es)
  block : ∀ σ σ' b, Rel D σ σ' → Free D (usesB · b) → Sim D σ σ' (block n M σ b) (block n M σ' b)
  stmts : ∀ σ σ' ss e, Rel D σ σ' → Free D (usesS · ss) → Free D (usesO · e) → Sim D σ σ' (stmts n M σ ss e) (stmts n M σ' ss e)

theorem arm_free {v new e} : ∀ {as : List (List Pat × RE)}, armOf v as = some (new, e) → Free D (usesA · as) → Free D (uses · e)
  | [], h, _ => by cases h
  | (ps, f) :: as, h, hf => by
    simp only [usesA] at hf; rw [Free.or] at hf
    simp only [armOf] at h; split at h
    · cases h; exact hf.1
    · exact arm_free h hf.2
    · cases h
theorem fields_free : ∀ {fs : List (String × RE)}, Free D (usesF · fs) → Free D (usesL · (fs.map (·.2)))
  | [], _ => fun _ _ => rfl
  | (_, _) :: fs, h => by
    simp only [usesF] at h; rw [Free.or] at h
    simp only [List.map_cons, usesL]; exact Free.or.2 ⟨h.1, fields_free h.2⟩

theorem blind (M : Module) (n : Nat) : Blind D M n := by
  induction n with
  | zero => constructor <;> intros <;> first | exact fun r h => absurd h (by simp [eval, block, stmts]) | exact fun r _ h => absurd h (by simp [evals])
  | succ n ih =>
    constructor
    · intro σ σ' e h hf
      cases e with
      | path p =>
        simp only [eval]
        match p with
        | [x] =>
          have hx : D.contains x = false := by
            cases e : D.contains x
            · rfl
            · have := hf x e; simp [uses] at this
          dsimp only; rw [h.lookup hx]
          split
          · exact .val (.refl h)
          · exact .one (.refl h)
        | [] | _ :: _ :: _ => exact .one (.refl h)
      | int k w => simp only [eval]; split; exact .val (.refl h); split; exact .val (.refl h); exact .none
      | chr | str => simp only [eval]; exact .val (.refl h)
      | unreachable => simp only [eval]; exact .none
      | cont => simp only [eval]; exact fun _ e => by cases e; exact ⟨_, rfl, .cont (.refl h)⟩
      | un o e => simp only [uses] at hf; simp only [eval]; exact .next (ih.eval _ _ _ h hf) fun _ _ _ h => .one (.refl h.rel)
      | cast e t => simp only [uses] at hf; simp only [eval]; exact .next (ih.eval _ _ _ h hf) fun _ _ _ h => .one (.refl h.rel)
      | field e f => simp only [uses] at hf; simp only [eval]; exact .next (ih.eval _ _ _ h hf) fun _ _ _ h => .one (.refl h.rel)
      | bin o a b =>
        simp only [uses] at hf; rw [Free.or] at hf; simp only [eval]
        refine .next (ih.eval _ _ _ h hf.1) fun v ρ ρ' h => ?_
        try dsimp only
        split
        · split
          · exact ih.eval _ _ _ h.rel hf.2
          · exact .val (.refl h.rel)
          · exact .none
        · split
          · split
            · exact ih.eval _ _ _ h.rel hf.2
            · exact .val (.refl h.rel)
            · exact .none
          · exact .next (ih.eval _ _ _ h.rel hf.2) fun _ _ _ h => .one (.refl h.rel)
      | method e m es =>
        simp only [uses] at hf; rw [Free.or] at hf; simp only [eval]
        exact .next (ih.eval _ _ _ h hf.1) fun v ρ ρ' h => .bind (ih.evals _ _ _ h.rel hf.2) fun _ _ _ h => .one (.refl h.rel)
      | index a i =>
        simp only [uses] at hf; rw [Free.or] at hf; simp only [eval]
        refine .next (ih.eval _ _ _ h hf.1) fun v ρ ρ' h => .next (ih.eval _ _ _ h.rel hf.2) fun _ _ _ h => ?_
        try dsimp only
        split
        · exact .one (.refl h.rel)
        · exact .none
      | tuple es =>
        simp only [uses] at hf; simp only [eval]
        exact .bind (ih.evals _ _ _ h hf) fun _ _ _ h => .val (.refl h.rel)
      | struct p fs base =>
        simp only [uses] at hf; rw [Free.or] at hf; simp only [eval]
        refine .bind (ih.evals _ _ _ h (fields_free hf.1)) fun _ _ _ h => ?_
        cases base with
        | none => exact .val (.refl h.rel)
        | some b =>
          have hb := hf.2; simp only [usesO] at hb
          refine .next (ih.eval _ _ _ h.rel hb) fun v _ _ h => ?_
          cases v <;> first | exact .none | skip
          dsimp only; split
          · exact .val (.refl h.rel)
          · exact .none
      | call f es =>
        simp only [uses] at hf; rw [Free.or] at hf; simp only [eval]
        refine .bind (ih.evals _ _ _ h hf.2) fun _ _ _ h' => ?_
        try dsimp only
        split
        · rename_i f
          have hx : D.contains f = false := by
            cases e : D.contains f
            · rfl
            · have := hf.1 f e; simp [uses] at this
          rw [h.lookup hx]
          split
          · exact .one (.refl h'.rel)
          · exact .none
          · split <;> exact .one (.refl h'.rel)
        · exact .one (.refl h'.rel)
        · exact .none
      | isMatch e ps =>
        simp only [uses] at hf; simp only [eval]
        refine .next (ih.eval _ _ _ h hf) fun v _ _ h => ?_
        cases anyPat v ps with | none => exact .none | some r => exact .val (.refl h.rel)
      | ifE q a b =>
        simp only [uses] at hf; rw [Free.or, Free.or] at hf; simp only [eval]
        refine .next (ih.eval _ _ _ h hf.1.1) fun v _ _ h => ?_
        split
        · exact ih.block _ _ _ h.rel hf.1.2
        · cases b with
          | none => exact .val (.refl h.rel)
          | some b => have hb := hf.2; simp only [usesE] at hb; exact ih.block _ _ _ h.rel hb
        · exact .none
      | ifLet p e a b =>
        simp only [uses] at hf; rw [Free.or, Free.or] at hf; simp only [eval]
        refine .next (ih.eval _ _ _ h hf.1.1) fun v _ _ h => ?_
        cases Pat.run v p with
        | none => exact .none
        | some r => cases r with
          | some new => exact .leave h.rel ⟨.append rfl h.rel, .append, .append⟩ (ih.block _ _ _ (.append rfl h.rel) hf.1.2)
          | none => cases b with
            | none => exact .val (.refl h.rel)
            | some b => have hb := hf.2; simp only [usesE] at hb; exact ih.block _ _ _ h.rel hb
      | matchE e as =>
        simp only [uses] at hf; rw [Free.or] at hf; simp only [eval]
        refine .next (ih.eval _ _ _ h hf.1) fun v _ _ h => ?_
        cases ha : armOf v as with
        | none => exact .none
        | some r => exact .leave h.rel ⟨.append rfl h.rel, .append, .append⟩ (ih.eval _ _ _ (.append rfl h.rel) (arm_free ha hf.2))
      | block b => simp only [uses] at hf; simp only [eval]; exact ih.block _ _ _ h hf
      | ret e =>
        simp only [uses] at hf; simp only [eval]
        exact .next (ih.eval _ _ _ h hf) fun _ _ _ _ _ e => by cases e; exact ⟨_, rfl, .ret⟩
    · intro σ σ' es h hf vs ρ hr
      cases es with
      | nil => simp only [evals] at hr ⊢; cases hr; exact ⟨_, rfl, .refl h⟩
      | cons e es =>
        simp only [usesL] at hf; rw [Free.or] at hf
        simp only [evals] at hr ⊢
        have he := ih.eval _ _ _ h hf.1
        cases hc : Model.eval n M σ e with
        | none => rw [hc] at hr; cases hr
        | some c =>
          obtain ⟨c', hc', ha⟩ := he c hc
          rw [hc] at hr; rw [hc']
          cases ha with
          | val ha =>
            dsimp only at hr ⊢
            simp only [Option.map_eq_some_iff] at hr
            obtain ⟨⟨vs', ρ2⟩, hs, e⟩ := hr
            · cases e
              obtain ⟨ρ2', h2, h3⟩ := ih.evals _ _ _ ha.rel hf.2 _ _ hs
              rw [h2]; exact ⟨_, rfl, ha.trans h3⟩
          | ret | cont => cases hr
    · intro σ σ' b h hf
      cases b with | mk ss e =>
      simp only [usesB] at hf; rw [Free.or] at hf
      simp only [Model.block]; exact .leave h (.refl h) (ih.stmts _ _ _ _ h hf.1 hf.2)
    · intro σ σ' ss e h hf he
      cases ss with
      | nil =>
        simp only [Model.stmts]
        cases e with
        | none => exact .val (.refl h)
        | some e => simp only [usesO] at he; exact ih.eval _ _ _ h he
      | cons s ss =>
        simp only [usesS] at hf; rw [Free.or] at hf
        cases s with
        | letS x t e => cases e with
          | none => simp only [Model.stmts]; exact .trans ⟨h.cons, .append (a := [_]), .append (a := [_])⟩ (ih.stmts _ _ _ _ h.cons hf.2 he)
          | some e =>
            have h1 := hf.1; simp only [uses1, usesO] at h1
            simp only [Model.stmts]
            refine .next (ih.eval _ _ _ h h1) fun v _ _ h => ?_
            cases typed t v with
            | none => exact .none
            | some v => exact .trans ⟨h.rel.cons, .append (a := [_]), .append (a := [_])⟩ (ih.stmts _ _ _ _ h.rel.cons hf.2 he)
        | letElse p e b =>
          have h1 := hf.1; simp only [uses1] at h1; rw [Free.or] at h1
          simp only [Model.stmts]
          refine .next (ih.eval _ _ _ h h1.1) fun v _ _ h => ?_
          cases Pat.run v p with
          | none => exact .none
          | some r => cases r with
            | some new => exact .trans ⟨.append rfl h.rel, .append, .append⟩ (ih.stmts _ _ _ _ (.append rfl h.rel) hf.2 he)
            | none =>
              have hb := ih.block _ _ _ h.rel h1.2
              intro r hr
              dsimp only [Option.bind] at hr ⊢
              split at hr
              · cases hr
              · obtain ⟨r', e, ha⟩ := hb r hr
                rw [e]; cases ha with
                | val => rename_i hn _ _ _ _; exact absurd hr (hn _ _)
                | ret => exact ⟨_, rfl, .ret⟩
                | cont ha => exact ⟨_, rfl, .cont ha⟩
        | assign x e =>
          have h1 := hf.1; simp only [uses1] at h1; rw [Free.or] at h1
          have hx := free_not h1.1
          simp only [Model.stmts]
          refine .next (ih.eval _ _ _ h h1.2) fun v _ _ h => ?_
          try dsimp only
          rw [h.rel.lookup hx]; split
          · exact .trans ⟨h.rel.set hx, .set, .set⟩ (ih.stmts _ _ _ _ (h.rel.set hx) hf.2 he)
          · exact .none
        | run e =>
          have h1 := hf.1; simp only [uses1] at h1
          simp only [Model.stmts]
          exact .next (ih.eval _ _ _ h h1) fun _ _ _ h => ih.stmts _ _ _ _ h.rel hf.2 he

end Leanto.Backend.Rust.Model
