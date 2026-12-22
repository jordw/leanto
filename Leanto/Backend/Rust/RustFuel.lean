import Leanto.Backend.Rust.RustModel
/-!
# More fuel changes nothing

What code gives with some fuel, it gives with more.
-/
namespace Leanto.Backend.Rust.Model
open Read

/-- `b` gives what `a` gives, if that is something. -/
def Le {α} (a b : Option α) : Prop := ∀ r, a = some r → b = some r
theorem Le.refl {α} (a : Option α) : Le a a := fun _ h => h
theorem Le.none {α} (b : Option α) : Le Option.none b := nofun
theorem Le.bind {α β} {a b : Option α} {f g : α → Option β} (h : Le a b) (hf : ∀ x, Le (f x) (g x)) : Le (a.bind f) (b.bind g) := by
  intro r hr
  cases a with
  | none => cases hr
  | some x => rw [h x rfl]; exact hf x r hr
theorem Le.map {α β} {a b : Option α} {f : α → β} (h : Le a b) : Le (a.map f) (b.map f) := by
  intro r hr
  cases a with
  | none => cases hr
  | some x => rw [h x rfl]; exact hr
theorem Le.next {a b : Option Ctl} {f g : Val → Env → Option Ctl} (h : Le a b) (hf : ∀ v ρ, Le (f v ρ) (g v ρ)) : Le (next a f) (next b g) := by
  intro r hr
  cases a with
  | none => cases hr
  | some x => rw [h x rfl]; cases x with | val v ρ => exact hf v ρ r hr | _ => exact hr

/-- One more is enough for each of them. -/
structure Step (n : Nat) : Prop where
  eval : ∀ M ρ e, Le (eval n M ρ e) (eval (n + 1) M ρ e)
  evals : ∀ M ρ es, Le (evals n M ρ es) (evals (n + 1) M ρ es)
  block : ∀ M ρ b, Le (block n M ρ b) (block (n + 1) M ρ b)
  stmts : ∀ M ρ ss e, Le (stmts n M ρ ss e) (stmts (n + 1) M ρ ss e)
  loop : ∀ M ρ b, Le (loop n M ρ b) (loop (n + 1) M ρ b)
  call : ∀ M f vs, Le (call n M f vs) (call (n + 1) M f vs)

theorem step (n : Nat) : Step n := by
  induction n with
  | zero => constructor <;> intros <;> exact fun r h => absurd h (by simp [eval, evals, block, stmts, loop, call])
  | succ n ih =>
    constructor
    · intro M ρ e
      rw [eval.eq_def (n + 1), eval.eq_def (n + 1 + 1)]
      cases e with
      | path | int | chr | str | unreachable | cont => exact Le.refl _
      | un | cast | field => exact .next (ih.eval _ _ _) fun _ _ => .refl _
      | bin =>
        refine .next (ih.eval _ _ _) fun v ρ => ?_
        dsimp only
        split
        · split <;> first | exact ih.eval _ _ _ | exact .refl _
        · split
          · split <;> first | exact ih.eval _ _ _ | exact .refl _
          · exact .next (ih.eval _ _ _) fun _ _ => .refl _
      | method => exact .next (ih.eval _ _ _) fun _ _ => .bind (ih.evals _ _ _) fun _ => .refl _
      | index => exact .next (ih.eval _ _ _) fun _ _ => .next (ih.eval _ _ _) fun _ _ => .refl _
      | tuple => exact .bind (ih.evals _ _ _) fun _ => .refl _
      | struct p fs base =>
        refine .bind (ih.evals _ _ _) fun _ => ?_
        cases base with
        | none => exact .refl _
        | some b => exact .next (ih.eval _ _ _) fun _ _ => .refl _
      | call f es =>
        refine .bind (ih.evals _ _ _) fun _ => ?_
        dsimp only
        split
        · split
          · exact .refl _
          · exact .refl _
          · split
            · exact .map (ih.call _ _ _)
            · exact .refl _
        · exact .refl _
        · exact .refl _
      | isMatch => exact .next (ih.eval _ _ _) fun _ _ => .refl _
      | ifE q a b =>
        refine .next (ih.eval _ _ _) fun v ρ => ?_
        split
        · exact ih.block _ _ _
        · cases b with | none => exact .refl _ | some b => exact ih.block _ _ _
        · exact .refl _
      | ifLet p e a b =>
        refine .next (ih.eval _ _ _) fun v ρ => .bind (.refl _) fun r => ?_
        cases r with
        | some new => exact .map (ih.block _ _ _)
        | none => cases b with | none => exact .refl _ | some b => exact ih.block _ _ _
      | matchE => exact .next (ih.eval _ _ _) fun _ _ => .bind (.refl _) fun _ => .map (ih.eval _ _ _)
      | block => exact ih.block _ _ _
      | ret => exact .next (ih.eval _ _ _) fun _ _ => .refl _
    · intro M ρ es
      rw [evals.eq_def (n + 1), evals.eq_def (n + 1 + 1)]
      cases es with
      | nil => exact .refl _
      | cons e es =>
        intro r hr
        dsimp only at hr
        cases h : eval n M ρ e with
        | none => rw [h] at hr; cases hr
        | some c =>
          rw [h] at hr
          simp only [ih.eval _ _ _ _ h]
          cases c with | val v ρ' => exact Le.map (ih.evals _ _ _) r hr | _ => cases hr
    · intro M ρ b
      cases b
      simp only [block]
      exact .map (ih.stmts _ _ _ _)
    · intro M ρ ss e
      rw [stmts.eq_def (n + 1), stmts.eq_def (n + 1 + 1)]
      cases ss with
      | nil => cases e with | none => exact .refl _ | some e => exact ih.eval _ _ _
      | cons s ss =>
        cases s with
        | letS x ty e =>
          cases e with
          | none => exact ih.stmts _ _ _ _
          | some e => exact .next (ih.eval _ _ _) fun _ _ => .bind (.refl _) fun _ => ih.stmts _ _ _ _
        | letElse p e b =>
          refine .next (ih.eval _ _ _) fun v ρ => .bind (.refl _) fun r => ?_
          cases r with
          | some new => exact ih.stmts _ _ _ _
          | none =>
            intro r hr
            cases h : block n M ρ b with
            | none => rw [h] at hr; cases hr
            | some c => rw [h] at hr; rw [ih.block _ _ _ _ h]; exact hr
        | assign x e =>
          refine .next (ih.eval _ _ _) fun v ρ => ?_
          split
          · exact ih.stmts _ _ _ _
          · exact .refl _
        | run e => exact .next (ih.eval _ _ _) fun _ _ => ih.stmts _ _ _ _
    · intro M ρ b r hr
      rw [loop] at hr ⊢
      cases h : block n M ρ b with
      | none => rw [h] at hr; cases hr
      | some c =>
        rw [h] at hr; rw [ih.block _ _ _ _ h]
        cases c with | ret => exact hr | val | cont => exact ih.loop _ _ _ _ hr
    · intro M f vs
      rw [call.eq_def (n + 1), call.eq_def (n + 1 + 1)]
      dsimp only
      cases M.fns.find? (·.name == f) with
      | none => exact .refl _
      | some g =>
        dsimp only
        split
        · exact .refl _
        · split
          · exact ih.loop _ _ _
          · intro r hr
            cases h : block n M (g.params.zip vs).reverse g.body with
            | none => rw [h] at hr; cases hr
            | some c => rw [h] at hr; rw [ih.block _ _ _ _ h]; exact hr

variable {n m : Nat} {M : Module} {ρ : Env}
theorem more {α} {f : Nat → Option α} (hf : ∀ n, Le (f n) (f (n + 1))) (h : n ≤ m) : Le (f n) (f m) := by
  induction h with | refl => exact .refl _ | step _ ih => exact fun r hr => hf _ r (ih r hr)
theorem eval_more {e} (h : n ≤ m) : Le (eval n M ρ e) (eval m M ρ e) := more (fun n => (step n).eval M ρ e) h
theorem evals_more {es} (h : n ≤ m) : Le (evals n M ρ es) (evals m M ρ es) := more (fun n => (step n).evals M ρ es) h
theorem block_more {b} (h : n ≤ m) : Le (block n M ρ b) (block m M ρ b) := more (fun n => (step n).block M ρ b) h
theorem stmts_more {ss e} (h : n ≤ m) : Le (stmts n M ρ ss e) (stmts m M ρ ss e) := more (fun n => (step n).stmts M ρ ss e) h
theorem loop_more {b} (h : n ≤ m) : Le (loop n M ρ b) (loop m M ρ b) := more (fun n => (step n).loop M ρ b) h
theorem call_more {f vs} (h : n ≤ m) : Le (call n M f vs) (call m M f vs) := more (fun n => (step n).call M f vs) h

/-! ## Variables -/

/-- What `r` leaves has as many variables as `ρ`; `most`: or more. -/
def Keeps (most : Bool) (ρ : Env) : Option Ctl → Prop
  | some (.val _ ρ') | some (.cont ρ') => ρ.length ≤ ρ'.length ∧ (most = false → ρ'.length = ρ.length)
  | _ => True
theorem Keeps.next {b ρ r k} (h : Keeps false ρ r) (hk : ∀ v ρ', ρ'.length = ρ.length → Keeps b ρ (k v ρ')) : Keeps b ρ (next r k) := by
  match r with
  | none => trivial
  | some (.val v ρ') => exact hk v ρ' (h.2 rfl)
  | some (.ret _) => trivial
  | some (.cont ρ') => exact ⟨h.1, fun _ => h.2 rfl⟩
theorem Keeps.one {b ρ ρ'} (h : ρ'.length = ρ.length) : ∀ {o : Option Val}, Keeps b ρ (o.map (Ctl.val · ρ'))
  | none => trivial
  | some _ => ⟨by omega, fun _ => h⟩
theorem Keeps.weak {b ρ r} (h : Keeps false ρ r) : Keeps b ρ r := by
  match r with
  | none | some (.ret _) => trivial
  | some (.val ..) | some (.cont _) => exact ⟨h.1, fun _ => h.2 rfl⟩
/-- A longer list of variables, cut to `ρ`'s length. -/
theorem Keeps.leave {b ρ ρ1 r} (h : Keeps b ρ1 r) (hl : ρ.length ≤ ρ1.length) : Keeps false ρ (r.map (·.leave ρ)) := by
  match r with
  | none | some (.ret _) => trivial
  | some (.val _ ρ') | some (.cont ρ') =>
    have := h.1
    simp only [Option.map_some, Ctl.leave, Keeps, pop, List.length_drop]; omega
theorem Keeps.of {b ρ ρ1 r} (h : Keeps b ρ1 r) (hl : ρ1.length = ρ.length) : Keeps b ρ r := by
  match r with
  | none | some (.ret _) => trivial
  | some (.val ..) | some (.cont _) => exact ⟨by have := h.1; omega, fun e => (h.2 e).trans hl⟩
theorem Keeps.more {ρ ρ1 r} (h : Keeps true ρ1 r) (hl : ρ.length ≤ ρ1.length) : Keeps true ρ r := by
  match r with
  | none | some (.ret _) => trivial
  | some (.val ..) | some (.cont _) => exact ⟨by have := h.1; omega, nofun⟩
theorem set_length : ∀ {ρ : Env} {x v}, (set ρ x v).length = ρ.length
  | [], _, _ => rfl
  | (y, _) :: ρ, x, v => by unfold set; split; rfl; exact congrArg (· + 1) set_length

structure Frame (n : Nat) : Prop where
  eval : ∀ M ρ e, Keeps false ρ (eval n M ρ e)
  evals : ∀ M ρ es vs ρ', evals n M ρ es = some (vs, ρ') → ρ'.length = ρ.length
  block : ∀ M ρ b, Keeps false ρ (block n M ρ b)
  stmts : ∀ M ρ ss e, Keeps true ρ (stmts n M ρ ss e)
theorem Keeps.args {n b M ρ es} {k : List Val × Env → Option Ctl} (ih : Frame n) (h : ∀ vs ρ', ρ'.length = ρ.length → Keeps b ρ (k (vs, ρ'))) :
    Keeps b ρ ((Model.evals n M ρ es).bind k) := by
  cases e : Model.evals n M ρ es with
  | none => trivial
  | some p => exact h _ _ (ih.evals _ _ _ _ _ e)
theorem frame (n : Nat) : Frame n := by
  induction n with
  | zero => constructor <;> intros <;> simp_all [eval, evals, block, stmts, Keeps]
  | succ n ih =>
    have block' : ∀ {M ρ ρ' b}, ρ'.length = ρ.length → Keeps false ρ (Model.block n M ρ' b) := fun h => (ih.block _ _ _).of h
    constructor
    · intro M ρ e
      cases e with
      | path p =>
        rw [eval.eq_def]; dsimp only
        split
        · split
          · exact ⟨Nat.le_refl _, fun _ => rfl⟩
          · exact .one rfl
        · exact .one rfl
      | int k w =>
        rw [eval.eq_def]; dsimp only
        split
        · exact ⟨Nat.le_refl _, fun _ => rfl⟩
        · split
          · exact ⟨Nat.le_refl _, fun _ => rfl⟩
          · trivial
      | chr | str | cont => rw [eval]; exact ⟨Nat.le_refl _, fun _ => rfl⟩
      | unreachable => rw [eval]; trivial
      | un | cast | field => rw [eval]; exact (ih.eval _ _ _).next fun _ _ h => .one h
      | bin o a b =>
        rw [eval]; refine (ih.eval _ _ _).next fun v ρ' h => ?_
        dsimp only
        split
        · split
          · exact (ih.eval _ _ _).of h
          · exact ⟨by omega, fun _ => h⟩
          · trivial
        · split
          · split
            · exact (ih.eval _ _ _).of h
            · exact ⟨by omega, fun _ => h⟩
            · trivial
          · exact ((ih.eval _ _ _).next fun _ _ h' => .one h').of h
      | method => rw [eval]; exact (ih.eval _ _ _).next fun _ _ h => Keeps.of (.args ih fun _ _ h' => .one h') h
      | index a i =>
        rw [eval]; refine (ih.eval _ _ _).next fun _ _ h => Keeps.of ((ih.eval _ _ _).next fun _ _ h' => ?_) h
        dsimp only; split
        · exact .one h'
        · trivial
      | tuple => rw [eval]; exact .args ih fun _ _ h => ⟨by omega, fun _ => h⟩
      | struct p fs base =>
        rw [eval]; refine .args ih fun _ _ h => ?_
        cases base with
        | none => exact ⟨by omega, fun _ => h⟩
        | some b =>
          refine Keeps.of ((ih.eval _ _ _).next fun v _ h' => ?_) h
          split
          · split
            · exact ⟨by omega, fun _ => h'⟩
            · trivial
          · trivial
      | call f es =>
        rw [eval]; refine .args ih fun _ _ h => ?_
        dsimp only; split
        · split
          · exact .one h
          · trivial
          · split <;> exact .one h
        · exact .one h
        · trivial
      | isMatch e ps =>
        rw [eval]; refine (ih.eval _ _ _).next fun v _ h => ?_
        cases anyPat v ps with | none => trivial | some r => exact ⟨by omega, fun _ => h⟩
      | ifE q a b =>
        rw [eval]; refine (ih.eval _ _ _).next fun v _ h => ?_
        split
        · exact block' h
        · cases b with | none => exact ⟨by omega, fun _ => h⟩ | some b => exact block' h
        · trivial
      | ifLet p e a b =>
        rw [eval]; refine (ih.eval _ _ _).next fun v ρ' h => ?_
        cases Pat.run v p with
        | none => trivial
        | some r => cases r with
          | some new => exact Keeps.of ((ih.block _ _ _).leave (by simp)) h
          | none => cases b with | none => exact ⟨by omega, fun _ => h⟩ | some b => exact block' h
      | matchE e as =>
        rw [eval]; refine (ih.eval _ _ _).next fun v ρ' h => ?_
        cases armOf v as with
        | none => trivial
        | some r => exact Keeps.of ((ih.eval _ _ _).leave (by simp)) h
      | block b => rw [eval]; exact ih.block _ _ _
      | ret e => rw [eval]; exact (ih.eval _ _ _).next fun _ _ _ => trivial
    · intro M ρ es vs ρ' h
      cases es with
      | nil => rw [evals] at h; cases h; rfl
      | cons e es =>
        rw [evals] at h
        have he := ih.eval M ρ e
        cases hc : eval n M ρ e with
        | none => rw [hc] at h; cases h
        | some c =>
          rw [hc] at h he
          cases c with
          | val v ρ1 =>
            dsimp only at h
            cases hs : evals n M ρ1 es with
            | none => rw [hs] at h; cases h
            | some p => rw [hs] at h; cases h; exact (ih.evals _ _ _ _ _ hs).trans (he.2 rfl)
          | ret | cont => cases h
    · intro M ρ b
      cases b
      rw [block]; exact (ih.stmts _ _ _ _).leave (Nat.le_refl _)
    · intro M ρ ss e
      have go : ∀ {ρ' ss}, ρ.length ≤ ρ'.length → Keeps true ρ (stmts n M ρ' ss e) := fun h => (ih.stmts _ _ _ _).more h
      cases ss with
      | nil => cases e with
        | none => rw [stmts]; exact ⟨Nat.le_refl _, nofun⟩
        | some e => rw [stmts]; exact (ih.eval _ _ _).weak
      | cons s ss => cases s with
        | letS x t e => cases e with
          | none => rw [stmts]; exact go (by simp)
          | some e =>
            rw [stmts]; refine (ih.eval _ _ _).next fun v ρ' h => ?_
            cases typed t v with | none => trivial | some v => exact go (by simp; omega)
        | letElse p e b =>
          rw [stmts]; refine (ih.eval _ _ _).next fun v ρ' h => ?_
          cases Pat.run v p with
          | none => trivial
          | some r => cases r with
            | some new => exact go (by simp; omega)
            | none =>
              have hb := (ih.block M ρ' b).of h
              dsimp only [Option.bind]
              cases hc : block n M ρ' b with
              | none => trivial
              | some c => rw [hc] at hb; cases c with | val => trivial | ret => trivial | cont => exact hb.weak
        | assign x e =>
          rw [stmts]; refine (ih.eval _ _ _).next fun v ρ' h => ?_
          split
          · exact go (by rw [set_length]; omega)
          · trivial
        | run e => rw [stmts]; exact (ih.eval _ _ _).next fun _ _ h => go (by omega)

theorem leave_same {ρ : Env} {r : Ctl} (h : Keeps false ρ (some r)) : r.leave ρ = r := by
  cases r with
  | ret => rfl
  | val _ ρ' | cont ρ' => simp only [Ctl.leave, pop, h.2 rfl, Nat.sub_self, List.drop_zero]

end Leanto.Backend.Rust.Model
