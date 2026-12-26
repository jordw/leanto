import Leanto.Backend.Flow.Body
import Leanto.Backend.Rust.RustSeq
/-!
# Rust as a `Body.Lang`
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Backend.Flow (Body.Lang Body.Then)
open Read (RE St B Pat blockLike)
open Model

def told : Ctl → Flow.Body.Ctl Val | .val v σ => .val v σ | .ret v => .ret v | .cont σ => .cont σ
theorem set_eq {y v} : ∀ {σ : Model.Env}, Flow.Body.set σ y v = Model.set σ y v
  | [] => rfl
  | (x, w) :: σ => by unfold Flow.Body.set Model.set; rw [set_eq]
def isNone (b : B) : Prop := b = .mk [] none
/-- `reserved`: the names that no variable has. -/
def body (reserved : List String) (M : Module) : Body.Lang Val where
  B := B
  X := RE
  R := (· ∈ reserved)
  unit := .unit
  hole := .unit
  Ev := Evals M
  Runs σ b Q := Runs M σ b fun r => Q (told r)
  Normal := Normal
  empty := .mk [] none
  letE y x b := after (.letS y [] (some x)) b
  letN y b := after (.letS y [] none) b
  assign y x b := after (.assign y x) b
  ret x := block [.run (.ret x)]
  cont := block [.run .cont]
  seq a b := andThen a b
  normal_empty := normal_empty
  normal_letE := normal_after
  normal_letN := normal_after
  normal_assign := normal_after
  normal_seq := normal_then
  run_empty h := .empty h
  run_letE hb _ hx h := after_let hb hx h
  run_letN hb _ h := after_decl hb h
  run_assign hb _ hx hy h := after_assign hb hx hy (by rw [← set_eq]; exact h)
  run_ret := by
    intro σ x v Q ⟨n, hx⟩ h
    refine runs_one (r := .ret v) ⟨n + 3, ?_⟩ (fun e he => by cases he; rfl) h
    have hx := hx (n + 1) (by omega); dsimp only at hx
    have e : eval (n + 2) M σ (.ret x) = some (.ret v) := by rw [eval, hx]; rfl
    simp only [stmts]; rw [e]; rfl
  run_cont := by
    intro σ Q h
    exact runs_one (r := .cont σ) ⟨3, by simp only [stmts, eval]; rfl⟩ (fun e he => by cases he; rfl) h
  run_seq := by
    intro σ a b Q hb h
    refine then_runs hb (h.imp fun r hr => ?_)
    cases r with
    | val v σ1 =>
      unfold Go'; dsimp only; split
      · rename_i e; exact hr.1 (empty_eq e)
      · rename_i e; exact hr.2 fun e' => e (by rw [e']; rfl)
    | ret | cont => exact hr
end Leanto.Backend.Rust.Tree
