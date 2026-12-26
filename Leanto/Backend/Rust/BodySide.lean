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

def bodySide (W : W) (M : Module) (cx : Cx) : Body.Side Val (List (String × String)) where
  toLang := body W.reserved M
  Same := Same W
  cx := cx
  Of (c : Cx) := c.w = W
  of h := (congrArg Cx.w h).trans
  Keep l := ∀ y ∈ W.reserved, y ∈ l
  keep h a y hy := h y (a y hy)
  Named _ := Named W
  called ns := ns.map (·.2)
  named h hn := hn.congr fun _ _ hy => h _ (List.mem_map_of_mem (f := (·.2)) (lookup_mem hy))

variable [JHost] {W : W} {K : Calls} {M : Module} {cx c : Cx} {ρ : JEnv} {σ : Model.Env} {T : Ty}
omit [JHost] in
theorem body_state (hW : W.ok = true ∧ cx.w = W) (h : Body.State (bodySide W M cx) c ρ σ) : State W c ρ σ where
  w := h.w
  ok := hW.1
  free l x := (h.free l x).1
  reserved y hy := ⟨h.keeps y hy, h.reserved y hy⟩
  bound := h.bound
  used := h.used
  once := h.once
  only := h.only
  apart := h.apart
  vars := h.vars
  facts p t k ns a w v d b e := h.facts p t k ns a w v d b (by rw [← hW.2] at e; cases t <;> exact e)
  named p t k ns a w d b e := h.named p t k ns a w d b (by rw [← hW.2] at e; cases t <;> exact e)
  still p t k ns a f y hy := h.still p t k ns a y (List.mem_map_of_mem (f := (·.2)) hy)
  nots p t k a w v d b e := h.nots p t k a w v d b (by rw [← hW.2] at e; cases t <;> exact e)
/-- **The statements of the general proof, in Rust.** -/
theorem body_ok (hW : W.ok = true ∧ cx.w = W) {ex : Nat → Rec} (hr : ∀ n, Good W K M (ex n)) {more} (hM : ∀ n go, Body.GoOk (bodySide W M cx) K T go → Body.GoOk (bodySide W M cx) K T (more n go)) (n : Nat) :
    Body.GoOk (bodySide W M cx) K T (Body.sts T ex more n) :=
  Body.sts_ok (L := bodySide W M cx) (fun n c t e x ρ σ hs hx w hw => ⟨fun _ h => absurd h List.not_mem_nil, hr n c t e x ρ σ (body_state hW hs) hx w hw⟩) hM n
end Leanto.Backend.Rust.Tree
