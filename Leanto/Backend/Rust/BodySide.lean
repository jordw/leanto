import Leanto.Backend.Rust.BodyRust
import Leanto.Backend.Rust.RustBranchProof
import Leanto.Backend.Flow.BodyStmts
/-!
# Rust: what the general proof of statements says of it
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Read (RE St B Pat blockLike)
open Model
attribute [local instance] rustLang

def bodySide (W : W) (M : Module) (cx : Cx) : Body.Side Val (List (String × String)) :=
  rustStateSpec.side W (body W.reserved M) cx

variable [JHost] {W : W} {K : Calls} {M : Module} {cx c : Cx} {ρ : JEnv} {σ : Model.Env} {T : Ty}
omit [JHost] in
theorem body_state (hW : W.ok = true ∧ cx.w = W) (h : Body.State (bodySide W M cx) c ρ σ) : State W c ρ σ :=
  Typed.State.ofBody rfl hW h
/-- **The statements of the general proof, in Rust.** -/
theorem body_ok (hW : W.ok = true ∧ cx.w = W) {ex : Nat → Rec} (hr : ∀ n, Good W K M (ex n)) {more} (hM : ∀ n go, Body.GoOk (bodySide W M cx) K T go → Body.GoOk (bodySide W M cx) K T (more n go)) (n : Nat) :
    Body.GoOk (bodySide W M cx) K T (Body.sts T ex more n) :=
  Body.sts_ok (L := bodySide W M cx) (fun n c t e x ρ σ hs hx w hw => ⟨fun _ h => absurd h List.not_mem_nil, hr n c t e x ρ σ (body_state hW hs) hx w hw⟩) hM n
end Leanto.Backend.Rust.Tree
