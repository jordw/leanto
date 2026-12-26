import Leanto.Backend.Go.GoRun
import Leanto.Backend.Go.GoStmts
import Leanto.Backend.Go.GoSameText
/-!
# The cases of a `switch`

Cases that do what the default does aren't written, and those that do the same are written once; one that is left is an `if`.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Leanto.Backend.TypeScript (leaves leavesS leavesC)
open Leanto.Backend.Go (Data Kind)
open Check.Read Model
attribute [local instance] goLang

section
variable [JHost] {W : W} {t : Ty} {d : Data}
omit [JHost] in
theorem case_chosen (hW : W.ok = true) (hd : W.data t = some d) {n fl} (hn : n ∈ d.ctors.map (·.1)) {C : String → String} (hC : ∀ k, C k = W.ctor d k) {body : Code → Code} {dl : Code} :
    ∀ {gs : List Arm}, (∀ g ∈ gs, ∀ k ∈ g.1, k ∈ d.ctors.map (·.1)) →
    caseOf (.data (W.ctor d n) fl) (gs.map fun (ns, ss, _) => (ns.map fun n => X.id (C n), none, body ss)) (some (body dl)) = some (body (Flow.chosen n (dl, false) gs).1)
  | [], _ => rfl
  | g :: gs, h => by
    obtain ⟨ns, ss, u⟩ := g
    have hl : (ns.map fun n => X.id (C n)).filterMap labelOf = ns.map (W.ctor d ·) := by
      rw [List.filterMap_map]; simp only [Function.comp_def, labelOf, hC]; exact List.filterMap_eq_map (f := fun k => W.ctor d k) ▸ rfl
    have hc : (ns.map (W.ctor d ·)).contains (W.ctor d n) = ns.contains n := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
      exact ⟨fun ⟨k, h1, h2⟩ => ctor_inj hW hd (h _ (.head _) k h1) hn h2 ▸ h1, fun h => ⟨n, h, rfl⟩⟩
    rw [List.map_cons, Flow.chosen_cons, caseOf, hl]
    simp only [isOf, hc, Option.bind_some]
    split; rfl
    exact case_chosen hW hd hn hC fun g h' => h g (.tail _ h')

end

theorem swArm_name {go : Flow.Go} {c : Cx} {e : JE} {kt : Ty} {y : String} {tagged : Bool} {p : String × List JS} {a : Arm} (h : swArm go c e kt y tagged p = some a) : a.1 = [p.1] := by
  unfold swArm at h; split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; rfl
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; rfl

theorem run_switch {M : Module} {σ : Model.Env} {v : Val} {x : X} {cs d} {b : Code} {r' : Ctl} (h : Evals M σ x v) (hc : caseOf v cs d = some b) (h' : Gives (stmts · M σ b) r') :
    Gives (stmt · M σ (.switch x cs d)) (Ctl.leave σ r') :=
  (h.bind (k := fun m v => (caseOf v cs d).bind fun b => (stmts m M σ b).map (Ctl.leave σ)) (by rw [hc]; exact Gives.map h')).succ fun _ => by rw [stmt]

end Leanto.Backend.Go.Tree
