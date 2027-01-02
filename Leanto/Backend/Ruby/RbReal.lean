import Leanto.Backend.Dyn.Over
import Leanto.Backend.Ruby.RbRtProof
import Leanto.Backend.Ruby.RbHost
/-!
# Generated Ruby, with rt.rb as it is

`realDy`: Ruby as RbModel.lean has it, but a call of a function of rt.rb gives what the function that was read from rt.rb returns
(RbRt.lean), and nothing if it wasn't read. `real_ok`: what the theorem of a file says of its functions, it says of them so.
-/
namespace Leanto.Backend.Ruby.Real
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree Leanto.Backend.Dyn Leanto.Backend.Ruby.Rt Leanto.Backend.Ruby.Model
open Dyn.Rt (the the_eq Returns)
open Check.Code (Fun)
attribute [local instance] rbLang rbHold

/-- A call of `f`: of rt.rb's, what it returns, whatever the functions of the host answer. -/
noncomputable def fn (is : Val → String → Bool) (f : String) (vs : List Val) : Option Val := match own f with
  | some g => the fun v => ∀ h, Returns (rtMod is h) g vs v
  | none => if (f.toList.take 3) = ['R', 't', '.'] then none else Model.fn is f vs
/-- What the model says of a function that remembers what it has checked. That it remembers only that isn't proved: a node has a mark if
all its parts passed the check that the mark is named for. -/
def ofModel (f : String) : Bool := f == "Rt.map_of"
/-- A call of `f`, of rt.rb, with `v` and a block: what it returns with any that answers `us` on the values that `Model.parts` names
(what it answers on others isn't asked), and any text for an error. -/
noncomputable def whole (f : String) (v : Val) (us : List Val) : Option Val := if ofModel f then some v else match own f, Model.parts f v with
  | some g, some vs => the fun w => ∀ is h k p, Kinds is → vs.mapM (fun v => h k [v]) = some us → Returns (rtMod is h) g [v, p, .fn k] w
  -- (Ruby's own `tap`)
  | none, some _ => if (f.toList.take 3) = ['R', 't', '.'] then none else some v
  | _, _ => none
/-- Ruby, with rt.rb. -/
@[reducible] noncomputable def realDy : Dy := rbDy.over fn whole

theorem kinds (M : Module) : Kinds (@isOf rbDy M) := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
/-- The model says nothing of a function of rt.rb that wasn't read. -/
theorem read_all {is f vs v} (e : Model.fn is f vs = some v) (ho : own f = none) : ¬ f.toList.take 3 = ['R', 't', '.'] := by
  unfold Model.fn at e
  split at e
  all_goals first
    | exact absurd ho (by rw [show own _ = some _ from rfl]; nofun)
    | (cases e; done)
theorem fn_le {is} (K : Kinds is) (f : String) (vs : List Val) : Le (Model.fn is f vs) (fn is f vs) := fun v e => by
  unfold fn; split
  · rename_i g hg
    exact the_eq (fun h => fn_returns K e hg) fun a b ha hb => (ha fun _ _ => none).one (hb fun _ _ => none)
  · rename_i ho; rw [ite_eq_right (read_all e ho)]; exact e
theorem whole_le (f : String) (v : Val) (vs us : List Val) (hp : Model.parts f v = some vs) (hq : ∃ q : Val → Option Val, vs.mapM q = some us) : Le (some v) (whole f v us) := fun w e => by
  cases e
  by_cases hm : ofModel f = true
  · unfold whole; rw [ite_eq_left hm]
  have hf : (∃ g, own f = some g) ∨ own f = none ∧ ¬ f.toList.take 3 = ['R', 't', '.'] := by
    unfold Model.parts at hp; split at hp <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨rfl, by decide⟩ | exact absurd rfl hm | cases hp
  rcases hf with ⟨g, hg⟩ | ⟨hg, no⟩
  case inr => unfold whole; rw [ite_eq_right hm, hg, hp]; exact ite_eq_right no
  obtain ⟨q, hq⟩ := hq
  unfold whole; rw [ite_eq_right hm, hg, hp]
  refine the_eq (fun is h k p K hu => given_returns K p hp hu hg fun e => hm (by rw [e]; rfl)) fun a b ha hb => ?_
  let h : Nat → List Val → Option Val := fun _ l => match l with | [v] => q v | _ => none
  exact (ha _ h 0 .nil (kinds ⟨[], [], fun _ _ => none⟩) hq).one (hb _ h 0 .nil (kinds ⟨[], [], fun _ _ => none⟩) hq)

/-- What a file's theorem says of a function, it says of it with rt.rb as it is. -/
theorem real_ok [J0 : JHost] {D : Types} {W : Dyn.W} {fns : List Fun} {cs : List Cls} {h : Nat → List Val → Option Val} {ts r vs v f}
    (H : ∀ us, AreHeld D (Tree.holds W) ts vs us → ∃ u, IsHeld D (Tree.holds W) r v u ∧ Gives (@Dyn.call rbDy · ⟨fns, cs, h⟩ f us) u) :
    ∀ us, AreHeld D (Tree.holds W) ts vs us → ∃ u, IsHeld D (Tree.holds W) r v u ∧ Gives (@Dyn.call realDy · ⟨fns, cs, h⟩ f us) u := fun us hu =>
  let ⟨u, a, b⟩ := H us hu; ⟨u, a, Gives.over (D := rbDy) b (fn_le (kinds _)) whole_le⟩
end Leanto.Backend.Ruby.Real
