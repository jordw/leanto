import Leanto.Backend.Dyn.BodyDyn
import Leanto.Backend.Flow.BodyStmts
/-!
# Python, Ruby and Java: what the general proof of statements says of them
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn

variable [Verification.Lang] [JHost] [Hold] [Dy]
/-- (They have no names for the parts of a value.) -/
def bodySide (W : W) (R : String → Prop) (declares : Bool) (M : Module) (cx : Cx) : Body.Side (Option Val) String where
  toLang := body R declares M
  Same t w v := ∃ u, v = some u ∧ Same W t w u
  cx := cx
  Of (c : Cx) := c.w = W
  of h := (congrArg Cx.w h).trans
  Keep _ := True
  keep _ _ := trivial
  Named _ _ _ _ _ _ := True
  called _ := []
  named _ _ := trivial

variable {W : W} {R : String → Prop} {K : Calls} {M : Module} {cx c : Cx} {ρ : JEnv} {σ : Flow.Body.Env (Option Val)} {τ : Env} {b : Bool} {T : Ty}
omit [Verification.Lang] [JHost] in
theorem body_state (hW : W.okTypes = true ∧ cx.w = W) (h : Body.State (bodySide W R b M cx) c ρ σ) (ht : Has R σ τ) : State W R c ρ τ where
  w := h.w
  ok := hW.1
  clear := ht.clear
  vars x y t w a b d := by
    obtain ⟨_, e, v, rfl, s⟩ := h.vars x y t w a b d
    exact ⟨v, ht.vals y v e, s⟩
  knows := by
    have hd : ∀ t, c.data t = cx.data t := fun t => (data_w h.w t).trans (data_w hW.2 t).symm
    exact ⟨fun p t k ns a w d b e ⟨v, f⟩ => h.facts p t k ns a w _ d b ((hd t).symm.trans e) ⟨v, rfl, f⟩, fun p t k a w d b e ⟨v, f⟩ => h.nots p t k a w _ d b ((hd t).symm.trans e) ⟨v, rfl, f⟩⟩
/-- **The statements of the general proof, in Python, Ruby and Java.** -/
theorem body_ok (hW : W.okTypes = true ∧ cx.w = W) {ex : Nat → Rec} (hr : ∀ n, Good W R K M (ex n)) {more} (hM : ∀ n go, Body.GoOk (bodySide W R b M cx) K T go → Body.GoOk (bodySide W R b M cx) K T (more n go)) (n : Nat) :
    Body.GoOk (bodySide W R b M cx) K T (Body.sts T ex more n) :=
  Body.sts_ok (fun n _ _ _ _ _ _ hs hx _ hw => ⟨fun _ h => absurd h List.not_mem_nil, fun _ ht =>
    let ⟨v, a, s⟩ := hr n (body_state hW hs ht) hx hw
    ⟨v, a, v, rfl, s⟩⟩) hM n
end Leanto.Backend.Dyn.Tree
