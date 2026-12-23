import Leanto.Backend.Dyn.Over
import Leanto.Backend.Python.PyRtProof
import Leanto.Backend.Python.PyHost
/-!
# Generated Python, with rt.py as it is

`realDy`: Python as PyModel.lean has it, but a call of a function of rt.py gives what the function that was read from rt.py returns
(PyRt.lean), and nothing if it wasn't read. `real_ok`: what the theorem of a file says of its functions, it says of them so.
-/
namespace Leanto.Backend.Python.Real
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree Leanto.Backend.Dyn Leanto.Backend.Python.Rt Leanto.Backend.Python.Model
open Check.Read (Fun)
attribute [local instance] pyLang pyHold

/-- The value that has the property, if one has. -/
noncomputable def the (p : Val → Prop) : Option Val := open Classical in if h : ∃ v, p v then some h.choose else none
theorem the_eq {p : Val → Prop} {v} (h : p v) (one : ∀ a b, p a → p b → a = b) : the p = some v := by
  have h' : ∃ v, p v := ⟨v, h⟩
  unfold the; rw [dif_pos h']; exact congrArg some (one _ _ h'.choose_spec h)
theorem returns_one {h f vs a b} (ha : Returns h f vs a) (hb : Returns h f vs b) : a = b := by
  obtain ⟨n, ha⟩ := ha; obtain ⟨m, hb⟩ := hb
  have := (ha (max n m) (Nat.le_max_left ..)).symm.trans (hb (max n m) (Nat.le_max_right ..))
  simpa using this

/-- A call of `f`: of rt.py's, what it returns, whatever the functions of the host answer. -/
noncomputable def fn (f : String) (vs : List Val) : Option Val := match own f with
  | some g => the fun v => ∀ h, Returns h g vs v
  | none => if (f.toList.take 3) = ['r', 't', '.'] then none else Model.fn f vs
/-- A call of `f`, of rt.py, with `v` and a check: what it returns with any that answers `us` on the values that `Model.parts` names
(what it answers on others isn't asked), and any text of an error. -/
noncomputable def whole (f : String) (v : Val) (us : List Val) : Option Val := match own f, Model.parts f v with
  | some g, some vs => the fun w => ∀ h k rest, rest.length = (if f = "rt.host_result" then 1 else 0) → vs.mapM (fun v => h k [v]) = some us → Returns h g (v :: .fn k :: rest) w
  | _, _ => none
/-- Python, with rt.py. -/
@[reducible] noncomputable def realDy : Dy := pyDy.over fn whole

/-- The model says nothing of a function of rt.py that wasn't read. -/
theorem read_all {f vs v} (e : Model.fn f vs = some v) (ho : own f = none) : ¬ f.toList.take 3 = ['r', 't', '.'] := by
  unfold Model.fn at e
  split at e
  all_goals first
    | exact absurd ho (by rw [show own _ = some _ from rfl]; nofun)
    | (cases e; done)
    | (intro h; revert h; decide)
theorem fn_le (f : String) (vs : List Val) : Le (Model.fn f vs) (fn f vs) := fun v e => by
  unfold fn; split
  · rename_i g hg
    exact the_eq (fun h => fn_returns e hg) fun a b ha hb => returns_one (ha fun _ _ => none) (hb fun _ _ => none)
  · rename_i ho; rw [ite_eq_right (read_all e ho)]; exact e
theorem whole_le (f : String) (v : Val) (vs us : List Val) (hp : Model.parts f v = some vs) (hq : ∃ q : Val → Option Val, vs.mapM q = some us) : Le (Model.whole f v us) (whole f v us) := fun w e => by
  obtain ⟨g, hg⟩ : ∃ g, own f = some g := by
    unfold Model.parts at hp; split at hp <;> first | exact ⟨_, rfl⟩ | cases hp
  obtain ⟨q, hq⟩ := hq
  unfold whole; rw [hg, hp]
  refine the_eq (fun h k rest hr hu => given_returns rest hr hp hu e hg) fun a b ha hb => ?_
  let h : Nat → List Val → Option Val := fun _ l => match l with | [v] => q v | _ => none
  exact returns_one (ha h 0 _ (List.length_replicate (a := Val.nil)) hq) (hb h 0 _ (List.length_replicate (a := Val.nil)) hq)

/-- What a file's theorem says of a function, it says of it with rt.py as it is. -/
theorem real_ok [J0 : JHost] {D : Types} {W : Dyn.W} {fns : List Fun} {cs : List Cls} {h : Nat → List Val → Option Val} {ts r vs v f}
    (H : ∀ us, AreHeld D (Tree.holds W) ts vs us → ∃ u, IsHeld D (Tree.holds W) r v u ∧ Gives (@Dyn.call pyDy · ⟨fns, cs, h⟩ f us) u) :
    ∀ us, AreHeld D (Tree.holds W) ts vs us → ∃ u, IsHeld D (Tree.holds W) r v u ∧ Gives (@Dyn.call realDy · ⟨fns, cs, h⟩ f us) u := fun us hu =>
  let ⟨u, a, b⟩ := H us hu; ⟨u, a, Gives.over (D := pyDy) b (fun _ => fn_le) whole_le⟩
end Leanto.Backend.Python.Real
