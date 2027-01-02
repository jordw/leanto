import Leanto.Backend.Flow.Body
import Leanto.Backend.Rust.RustBranchProof
/-!
# Rust as a `Body.Lang`
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Backend.Flow (Body.Lang Body.Then)
open Read (RE St B Pat blockLike)
open Model

def asTold : Ctl → Flow.Body.Ctl Val | .val v σ => .val v σ | .ret v => .ret v | .cont σ => .cont σ
theorem set_eq {y v} : ∀ {σ : Model.Env}, Flow.Body.set σ y v = Model.set σ y v
  | [] => rfl
  | (x, w) :: σ => by unfold Flow.Body.set Model.set; rw [set_eq]
@[reducible] def code : Flow.Body.Code where
  B := B
  X := RE
  empty := .mk [] none
  letE _ y x b := after (.letS y none (some x)) b
  letN _ y b := after (.letS y none none) b
  assign y x b := after (.assign y x) b
  ret x := block [.run (.ret x)]
  cont := block [.run .cont]
  seq a b := andThen a b
  tail := true
  value := gives
  letB y a b := after (.letS y none (some (asValue a))) b
/-- `reserved`: the names that no variable has. -/
def body (reserved : List String) (M : Module) : Body.Lang Val where
  toCode := code
  R := (· ∈ reserved)
  unit := .unit
  hole := .unit
  Ev σ x P := ∃ v, Evals M σ x v ∧ P v
  Runs σ b Q := Runs M σ b fun r => Q (asTold r)
  Normal := Normal
  Free D b := Free D (usesB · b)
  FreeX D x := Free D (uses · x)
  normal_empty := normal_empty
  normal_letE := normal_after
  normal_letN := normal_after
  normal_assign := normal_after
  normal_seq := normal_then
  normal_ret := fun {x} => normal_block [.run (.ret x)] none
  normal_cont := normal_block [.run .cont] none
  normal_value := trivial
  normal_letB _ := normal_after
  free_letE h := by simpa only [uses1, usesO] using free_after.1 h
  free_letN h := (free_after.1 h).2
  free_assign h := let ⟨a, b⟩ := free_after.1 h; ⟨(Free.or.1 a).2, b⟩
  free_ret h := by simpa only [code, uses_block, usesS, uses1, uses, usesO, Bool.or_false] using h
  free_value h := by simpa only [code, uses_gives] using h
  free_seq := free_then.1
  free_letB h := by simpa only [code, uses1, usesO, uses_value] using free_after.1 h
  there h := fun ⟨v, a, p⟩ => ⟨v, evals_there h ghost_rel a, p⟩
  run_value _ := fun ⟨v, a, p⟩ q => .gives (evals_runs a (q v p))
  run_mono i h := h.imp fun _ q => i _ q
  run_empty h := .empty h
  run_letE hb _ := fun ⟨_, hx, p⟩ h => after_let hb hx (h _ [] p rfl)
  run_letN hb _ h := after_decl hb h
  run_assign hb _ := fun ⟨_, hx, p⟩ hy h => after_assign hb hx hy (by rw [← set_eq]; exact h _ [] p rfl)
  run_letB _ hb _ h := after_letE hb (asValue_runs (h.imp fun r hr => by cases r <;> exact hr))
  run_ret := by
    intro σ x P Q ⟨v, ⟨n, hx⟩, p⟩ h
    refine runs_one (s := .run (.ret x)) (r := .ret v) ⟨n + 3, ?_⟩ (fun e he => by cases he; rfl) (h v p)
    have hx := hx (n + 1) (by omega); dsimp only at hx
    have e : eval (n + 2) M σ (.ret x) = some (.ret v) := by rw [eval, hx]; rfl
    simp only [stmts]; rw [e]; rfl
  run_cont := by
    intro σ Q h
    exact runs_one (s := .run .cont) (r := .cont σ) ⟨3, by simp only [stmts, eval]; rfl⟩ (fun e he => by cases he; rfl) h
  run_seq := by
    intro σ a b Q hb h
    refine then_runs hb (h.imp fun r hr => ?_)
    replace hr := hr.here
    cases r with
    | val v σ1 =>
      rcases hr with ⟨e, hq⟩ | ⟨e, hq⟩
      · subst e; exact hq
      · rcases e with e | e
        · subst e; exact go_unit hq
        · unfold Go'; dsimp only; rw [ite_eq_right fun e' => e (empty_eq e')]; exact hq
    | ret | cont => exact hr
end Leanto.Backend.Rust.Tree
