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

end Leanto.Backend.Rust.Model
