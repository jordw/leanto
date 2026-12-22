import Leanto.Cli.Gen
import tests.fixtures.small.Fixtures.CallbacksOrder
/-!
# The theorems about host functions are about functions that exist

A theorem of a function that takes one from the host assumes that the host's function does what Lean's does (`HostOK`). An
assumption that nothing meets would make the theorem say nothing, and Lean would accept it all the same. So here are two
functions of different types, any `p : Nat → Bool` and `f : Nat → Nat`, for which it is proved in each language; with them the
theorem that gen proves of `ifOrder` gives a run of its code, and the result that Lean gives.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Verification.ToJS

namespace Small.HostHolds

/-- Function 0 is `p`, and 1 is `f`. -/
def ty (k : Nat) : Ty := if k = 0 then .fn .nat (.data "Bool") else .fn .nat .nat
@[reducible] def oracle (p : Nat → Bool) (f : Nat → Nat) : Oracle where
  ext k vs := match vs with
    | [.nat n] => if k = 0 then some (enc (p n)) else some (enc (f n))
    | _ => none
/-- The host's: `dec` reads a number as the language holds it. -/
@[reducible] def host [Lang] (dec : J → Option Nat) (p : Nat → Bool) (f : Nat → Nat) : JHost where
  ty := ty
  host k _ ws := match ws with
    | [w] => (dec w).map fun n => if k = 0 then .bool (p n) else Lang.nat (f n)
    | _ => none

theorem rep_bool [Lang] [JHost] (D : Types) (b : Bool) : Rep D (.data "Bool") (enc b) (.bool b) := by
  cases b
  · exact Rep.data (D := D) (d := boolDef) (t := 0) (vs := []) (js := []) rfl rfl .nil
  · exact Rep.data (D := D) (d := boolDef) (t := 1) (vs := []) (js := []) rfl rfl .nil

/-- The assumption holds of them. -/
theorem holds [Lang] {dec : J → Option Nat} (hd : ∀ n, dec (Lang.nat n) = some n) (p : Nat → Bool) (f : Nat → Nat) (D : Types) :
    @HostOK _ (host dec p f) (oracle p f) D := by
  letI := host dec p f; letI := oracle p f
  intro k ts r vs ws v ha hn hr he
  by_cases h : k = 0
  · subst h
    match ts, ha with
    | [], ha => cases ha; cases hn
    | [.nat], ha =>
      cases ha
      cases hr with | cons h1 h2 => cases h2; cases h1; cases he; exact ⟨_, by simp only [JHost.host, hd, Option.map]; rfl, rep_bool D _⟩
  · have e : JHost.ty k = .fn .nat .nat := ite_eq_right h
    rw [e] at ha
    match ts, ha with
    | [], ha => cases ha; cases hn
    | [.nat], ha =>
      cases ha
      cases hr with | cons h1 h2 =>
        cases h2; cases h1
        simp only [Oracle.ext, h, ite_false, Option.some.injEq] at he; subst he
        exact ⟨_, by simp only [JHost.host, hd, Option.map, h, ite_false], .nat⟩

/-- The arguments of `ifOrder`, as a language holds them. -/
theorem args [Lang] (dec p f) (D : Types) (a : Nat) : letI := host dec p f
    RepL D [.fn .nat (.data "Bool"), .fn .nat .nat, .nat] [.nat 0, .nat 1, .nat a]
      [.fn 0 (.fn .nat (.data "Bool")), .fn 1 (.fn .nat .nat), Lang.nat a] :=
  letI := host dec p f; .cons (.fn rfl) (.cons (.fn rfl) (.cons .nat .nil))

def big : J → Option Nat | .big i => some i.toNat | _ => none
def goNat : J → Option Nat | .gnat g => some g.val | _ => none
def rustNat : J → Option Nat | .rnat g => some g.val | _ => none

elab "#host_proofs" : command => liftTermElabM do
  for t in Leanto.Cli.Gen.targets do
    let roots := [``Small.Fixtures.CallbacksOrder.ifOrder]
    let st ← translateAll roots t.forms
    let base := `Small.HostHolds ++ t.suffix
    proveAll base st false
    discard <| Leanto.Backend.TypeScript.proveLang t.lang t.ok t.suffix (t.cfg st) base st roots
#host_proofs

open Small.Fixtures.CallbacksOrder (ifOrder)
/-- What `ifOrder`'s code gives in the language `L`, by gen's theorem `h` of it. -/
macro "gives " n:ident L:ident dec:ident h:ident spec:term : command => `(
  theorem $n (p : Nat → Bool) (f : Nat → Nat) (a : Nat) : letI := $L; letI := host $dec p f
      ∃ (JP : JProg) (fn : JFn), Runs JP fn [.fn 0 (.fn .nat (.data "Bool")), .fn 1 (.fn .nat .nat), Lang.nat a] (Lang.nat (ifOrder p f a)) := by
    letI := $L; letI := host $dec p f
    obtain ⟨JP, fn, w, _, _, _, run, rep⟩ := $h (oracle p f) p f a 0 (fun _ => rfl) 1 (fun _ => rfl) ty (host $dec p f).host (holds $spec p f _) (args $dec p f _ a)
    cases rep; exact ⟨JP, fn, run⟩)
gives ts jsLang big Small.Fixtures.CallbacksOrder.ifOrder.typescript (fun _ => rfl)
gives go Leanto.Backend.Go.goLang goNat Small.Fixtures.CallbacksOrder.ifOrder.golang (fun n => congrArg some (RuntimeGo.natOf_spec n).2)
gives rb Leanto.Backend.Ruby.rbLang big Small.Fixtures.CallbacksOrder.ifOrder.ruby (fun _ => rfl)
gives py Leanto.Backend.Python.pyLang big Small.Fixtures.CallbacksOrder.ifOrder.python (fun _ => rfl)
gives java Leanto.Backend.Java.javaLang big Small.Fixtures.CallbacksOrder.ifOrder.java (fun _ => rfl)
gives rust Leanto.Backend.Rust.rustLang rustNat Small.Fixtures.CallbacksOrder.ifOrder.rust (fun n => congrArg some (Leanto.Backend.Rust.natOf_spec n).2)

/-- info: 'Small.HostHolds.ts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ts
/-- info: 'Small.HostHolds.go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms go
/-- info: 'Small.HostHolds.rb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rb
/-- info: 'Small.HostHolds.py' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms py
/-- info: 'Small.HostHolds.java' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms java
/-- info: 'Small.HostHolds.rust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rust

end Small.HostHolds
