import tests.fixtures.small.HostHolds
/-!
# A TypeScript file's theorems about host functions are about functions that exist

As HostHolds.lean, for the assumption of the theorems about a whole TypeScript file (`HostFns`), which speaks of TypeScript's own
values. Any `p : Nat → Bool` and `f : Nat → Nat`, as functions of bigints, meet it, and with them the theorem that gen proves of
`ifOrder` in its file gives a run of that file, and the result that Lean gives.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Backend Leanto.Backend.TypeScript
open Small.Fixtures.CallbacksOrder (ifOrder)

namespace Small.HostHoldsTS
open Small.HostHolds (ty oracle rep_bool)
attribute [local instance] jsLang

/-- The host's functions, as TypeScript has them. -/
def fns (p : Nat → Bool) (f : Nat → Nat) (k : Nat) : List Val → Option Val
  | [.big i] => some (if k = 0 then .bool (p i.toNat) else .big (f i.toNat))
  | _ => none

/-- The assumption holds of them, whatever else is said of what the functions return. -/
theorem holds (ext) (p : Nat → Bool) (f : Nat → Nat) (D : Types) : @HostFns ⟨ty, ext⟩ (oracle p f) D (fns p f) := by
  letI : JHost := ⟨ty, ext⟩; letI := oracle p f
  intro k ts r vs v ws ha hn hr he
  by_cases h : k = 0
  · subst h
    match ts, ha with
    | [], ha => cases ha; cases hn
    | [.nat], ha =>
      cases ha
      cases hr with | cons h1 h2 =>
        cases h2; cases h1; cases he
        refine ⟨⟨_, .cons .big .nil⟩, fun us s => ?_⟩
        cases s with | cons s1 s2 => cases s2; cases s1; exact ⟨_, rfl, rfl, _, rep_bool D _, .bool⟩
  · have e : JHost.ty k = .fn .nat .nat := ite_eq_right h
    rw [e] at ha
    match ts, ha with
    | [], ha => cases ha; cases hn
    | [.nat], ha =>
      cases ha
      cases hr with | cons h1 h2 =>
        cases h2; cases h1
        simp only [Oracle.ext, h, ite_false, Option.some.injEq] at he; subst he
        refine ⟨⟨_, .cons .big .nil⟩, fun us s => ?_⟩
        cases s with | cons s1 s2 => cases s2; cases s1; exact ⟨_, by simp only [fns, h, ite_false]; rfl, rfl, _, .nat, .big⟩

elab "#file_proofs" : command => liftTermElabM do
  let roots := [``ifOrder]
  let base := `Small.HostHoldsTS.file
  let (st, _) ← HostTwin.translateWith base roots true
  let (text, _) ← moduleText st roots "./rt.ts"
  proveAll base st false
  let (thms, not) ← proveText text (cfgOf st) base st roots roots
  unless not.isEmpty && thms.length == 1 do throwError "not covered: {not}"
#file_proofs

/-- What the file's `ifOrder` gives, called with the host's functions 0 and 1 and a bigint. -/
theorem ts (p : Nat → Bool) (f : Nat → Nat) (a : Nat) : Calls (file.file.at (fns p f)) "ifOrder" [.fn 0, .fn 1, .big a] (.big (ifOrder p f a)) := by
  letI : JHost := ⟨ty, fun _ _ _ => none⟩
  obtain ⟨u, ⟨w, hw, s⟩, run⟩ := Small.Fixtures.CallbacksOrder.ifOrder.typescript.file (oracle p f) p f a 0 (fun _ => rfl) 1 (fun _ => rfl) ty (fns p f)
    (holds _ p f _) [.fn 0, .fn 1, .big a]
    ⟨_, .cons (.fn rfl) (.cons (.fn rfl) (.cons .nat .nil)), .cons .fn (.cons .fn (.cons .big .nil))⟩
  cases hw; cases s; exact run

/-- info: 'Small.HostHoldsTS.ts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ts

end Small.HostHoldsTS
