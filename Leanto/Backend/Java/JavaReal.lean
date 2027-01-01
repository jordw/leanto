import Leanto.Backend.Dyn.Over
import Leanto.Backend.Java.JavaRtProof
import Leanto.Backend.Java.JavaHost
/-!
# Generated Java, with Rt.java as it is

`realDy`: Java as JavaModel.lean has it, but a call of a function of Rt.java gives what the method that was read from Rt.java returns
(JavaRt.lean), and nothing if it wasn't read. `real_ok`: what the theorem of a file says of its functions, it says of them so.

Java has no array and no string of 2 ^ 31 or more, and no such number of bits (`Fits`). A call that is given one, or would make one, is
as JavaModel.lean has it: of what Java does then, which is to throw, nothing is said here.
-/
namespace Leanto.Backend.Java.Real
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree Leanto.Backend.Dyn Leanto.Backend.Java.Rt Leanto.Backend.Java.Model
open Dyn.Rt (the the_eq Returns)
open Check.Read (Fun)
open Classical
attribute [local instance] javaLang javaHold

/-- Java has room for what `f` is given and for what it gives. -/
def Room (f : String) (vs : List Val) : Prop := (∀ u ∈ vs, Fits u) ∧ ∀ v, Model.fn f vs = some v → Fits v
/-- A call of `f`: of Rt.java's, what it returns, whatever the functions of the host answer, and of whatever class a list of theirs is. -/
noncomputable def fn (f : String) (vs : List Val) : Option Val := match own f with
  | some g => if Room f vs then the fun v => ∀ mine h, Returns (rtMod mine h) g vs v else Model.fn f vs
  | none => if (f.toList.take 3) = ['R', 't', '.'] then none else Model.fn f vs
/-- What the model says of a function that remembers what it has checked. That it remembers only that isn't proved: a node has a mark if
all its parts passed the check that the mark is named for. -/
def ofModel (f : String) : Bool := f == "Rt.badMap"
/-- A call of `f`, of Rt.java, with `v` and a check: what it returns with any that answers `us` on the values that `Model.parts` names
(what it answers on others isn't asked), and any text for an error. -/
noncomputable def whole (f : String) (v : Val) (us : List Val) : Option Val := if ofModel f then Model.whole f v us else match own f, Model.parts f v with
  | some g, some vs => if Fits v then the fun w => ∀ mine h k p, vs.mapM (fun v => h k [v]) = some us → Returns (rtMod mine h) g (args g v k p) w else Model.whole f v us
  | _, _ => none
/-- Java, with Rt.java. -/
@[reducible] noncomputable def realDy : Dy := javaDy.over (fun _ => fn) whole

/-- The model says nothing of a function of Rt.java that wasn't read. -/
theorem read_all {f vs v} (e : Model.fn f vs = some v) (ho : own f = none) : ¬ f.toList.take 3 = ['R', 't', '.'] := by
  unfold Model.fn at e
  split at e
  all_goals first
    | (decide; done)
    | exact absurd ho (by rw [show own _ = some _ from rfl]; nofun)
    | (cases e; done)
theorem fn_le (f : String) (vs : List Val) : Le (Model.fn f vs) (fn f vs) := fun v e => by
  unfold fn; split
  · rename_i g hg
    split
    · rename_i r
      exact the_eq (fun _ h => fn_returns e hg r.1 (r.2 _ e)) fun a b ha hb => (ha true fun _ _ => none).one (hb true fun _ _ => none)
    · exact e
  · rename_i ho; rw [ite_eq_right (read_all e ho)]; exact e
theorem whole_le (f : String) (v : Val) (vs us : List Val) (hp : Model.parts f v = some vs) (hq : ∃ q : Val → Option Val, vs.mapM q = some us) : Le (Model.whole f v us) (whole f v us) := fun w e => by
  by_cases hm : ofModel f = true
  · unfold whole; rw [ite_eq_left hm]; exact e
  obtain ⟨g, hg⟩ : ∃ g, own f = some g := by
    unfold Model.parts at hp; split at hp <;> first | exact ⟨_, rfl⟩ | exact absurd rfl hm | cases hp
  obtain ⟨q, hq⟩ := hq
  unfold whole; rw [ite_eq_right hm, hg, hp]; dsimp only
  split
  · rename_i r
    refine the_eq (fun mine h k p hu => given_returns p hp hu e hg r fun e => hm (by rw [e]; rfl)) fun a b ha hb => ?_
    let h : Nat → List Val → Option Val := fun _ l => match l with | [v] => q v | _ => none
    exact (ha true h 0 .nil hq).one (hb true h 0 .nil hq)
  · exact e

/-- What a file's theorem says of a function, it says of it with Rt.java as it is. -/
theorem real_ok [J0 : JHost] {D : Types} {W : Dyn.W} {fns : List Fun} {cs : List Cls} {h : Nat → List Val → Option Val} {ts r vs v f}
    (H : ∀ us, AreHeld D (Tree.holds W) ts vs us → ∃ u, IsHeld D (Tree.holds W) r v u ∧ Gives (@Dyn.call javaDy · ⟨fns, cs, h⟩ f us) u) :
    ∀ us, AreHeld D (Tree.holds W) ts vs us → ∃ u, IsHeld D (Tree.holds W) r v u ∧ Gives (@Dyn.call realDy · ⟨fns, cs, h⟩ f us) u := fun us hu =>
  let ⟨u, a, b⟩ := H us hu; ⟨u, a, Gives.over (D := javaDy) b fn_le whole_le⟩
end Leanto.Backend.Java.Real
