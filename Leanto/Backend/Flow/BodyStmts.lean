import Leanto.Backend.Flow.BodyLet
/-!
# Statements do what the proved tree's do, in any language
-/
namespace Leanto.Backend.Body
open Flow.Body (Lang Env Ctl Then Given)
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS Leanto.Backend.Tree
open Leanto.Backend.Go (Data Kind)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {V β : Type} {L : Side V β}
variable [Verification.Lang] [JHost] {K : Calls} {T : Ty} {S S' : List String} {c c' c0 : Cx β} {ρ ρ' ρ0 ρ1 : JEnv} {σ σ' σ0 σ1 : Env V} {γ γ' : Env V}
  {t : Ty} {w : J} {v : V} {x y : String} {Q : Ctl V → Prop} {k : Rest L} {last la : Tail} {b : L.B} {ss : List JS} {o : Out}
variable {r : Rec L} {go : Go L} {rest : List JS}
variable {ex : Nat → Rec L} {more : Nat → Go L → Go L}
/-- **What `sts` writes for statements does what they do**, where the expressions and the other statements do. -/
theorem sts_ok (hr : ∀ n, Good L K (ex n)) (hM : ∀ n go, GoOk L K T go → GoOk L K T (more n go)) : ∀ n, GoOk L K T (sts T ex more n)
  | 0 => ⟨fun h => by simp [sts] at h, fun _ h => by simp [sts] at h, fun _ _ _ _ h => by simp [sts] at h⟩
  | n + 1 => by
    have hG := sts_ok hr hM n
    refine ⟨fun h => by simpa only [sts] using h, ?_, ?_⟩
    · intro c last ss k b hk h
      unfold sts at h; split at h
      · exact hk _ _ h
      · split at h; · cases h
        exact stConst_normal hG hk h
      · split at h; · cases h
        exact stDecl_normal (hr n) hG hk h
      · exact stSet_normal hG hk h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨_, _, rfl⟩ := h; split; · exact L.normal_value
        · exact L.normal_ret
      · cases h; split; · exact L.normal_empty
        · exact L.normal_cont
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨_, h1, _, h2, rfl⟩ := h; exact L.normal_seq (hG.normal done_normal h1) (hG.normal hk h2)
      · exact (hM n _ hG).normal hk h
    · intro S c0 ρ0 σ0 c ρ σ γ last ss k b o Q hA hk hS hkn h hf hd E
      unfold sts at h; split at h
      · cases hd
        exact E.1 _ _ _ _ h hA hf ⟨.refl, fun z hz => by simp [giving] at hz, fun _ _ _ => by simp [giving]⟩
      · split at h; · cases h
        rename_i x t e rest hh
        have hh : c.has x = false := by simpa using hh
        obtain ⟨hv, _⟩ := not_has hh
        cases hd with
        | subRet s | subCont s | subNext s => cases s
        | @const _ _ _ _ w _ _ h1 h2 =>
        obtain ⟨n1, n2, n3⟩ := hA.new (w := w) hh
        exact stConst_ok (hr n) hG hA hA hk (fun x hx => hS x (by simpa [sets, sets1] using hx)) hkn h hf hv n3 (fun z hz => look_cons_ne hz) (fun u hu => by rw [look_cons_eq] at hu; cases hu; rfl) n1 n2 h1 h2
          (fun ns => E.rest (declare_under hA hv ns) (fun _ z hz => by simp [giving1] at hz) fun _ _ _ _ => by simp [giving1])
      · split at h; · cases h
        rename_i x t rest hh
        have hh : c.has x = false := by simpa using hh
        cases hd with
        | subRet s | subCont s | subNext s => cases s
        | @decl _ _ _ _ _ h2 =>
        exact stDecl_ok (hr n) hG hA hk (fun x hx => hS x (by simpa [sets, sets1] using hx)) hkn h hf hh h2 E
      · cases hd with
        | subRet s | subCont s | subNext s => cases s
        | set h1 h2 => exact stSet_ok (hr n) hG hA hk hS hkn h hf h1 h2 E
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨x, hx, rfl⟩ := h
        cases hd with
        | subRet s | subCont s | subNext s => cases s
        | ret h1 =>
        split at hf
        · rename_i hl
          rw [ite_eq_left hl]
          exact L.run_value hl.1 (ghost_ev hA.ghost (hr n) hx (L.free_value hf) h1) fun v sv => (E v sv).2 hl.2 σ
        · rename_i hl
          rw [ite_eq_right hl]
          exact L.run_ret (ghost_ev hA.ghost (hr n) hx (L.free_ret hf) h1) fun v sv => (E v sv).1
      · cases h
        cases hd with
        | subRet s | subCont s | subNext s => cases s
        | cont =>
        have := E σ hA.since
        split
        · rename_i hl; exact L.run_empty (this.2 hl)
        · exact L.run_cont this.1
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨a, h1, bm, h2, rfl⟩ := h
        obtain ⟨bd, o', sel, d1, d2⟩ := sel_ok rfl hd
        cases sel
        exact stBlock_ok hG hA hk hS hkn h1 h2 hf d1 d2 E
      · exact (hM n _ hG).does hA hk hS hkn h hf hd E
theorem nothing_ok {n} : GoOk L K T (nothing n go) :=
  ⟨fun h => by simp [nothing] at h, fun _ h => by simp [nothing] at h, fun _ _ _ _ h => by simp [nothing] at h⟩
end Leanto.Backend.Body
