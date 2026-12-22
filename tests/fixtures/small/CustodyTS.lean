import Leanto.Backend.TypeScript.TSPrint
import Leanto.Backend.TypeScript.TreeProof
/-!
# One function, from Lean to the text of its TypeScript

`text` is what gen writes for `share` and `owes`. The theorems at the end are about the functions that `text` reads as,
with the code of rt.ts: a call of one gives what the Lean function gives.
-/
namespace Small.Custody
open Lean Meta Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Backend.TypeScript
attribute [local instance] jsLang

/-- What each of `people` pays of `total`, … -/
def share (total people : Nat) : Nat := total / people
/-- … when the first ones pay what is left over. -/
def owes (total people i : Nat) : Nat := if i < total % people then share total people + 1 else share total people

#small owes

elab "written_text" : term => do
  return toExpr (← moduleText (← translateAll [``share, ``owes]) [``share, ``owes] "./rt.ts").1
/-- The generated file. -/
def text : String := written_text
elab "written_functions" : term => do
  let (fs, no) := readFunctions (← unsafe evalExpr String (mkConst ``String) (mkConst ``text))
  unless no.isEmpty do throwError "not read: {no}"
  return X.quote.list (mkConst ``Func) (fs.map Func.quote)
/-- The generated file's functions, with rt.ts. -/
def ts : Leanto.Backend.TypeScript.Module := ⟨written_functions, rt, fun _ _ => none⟩

def cfg : ToJS.Cfg := ⟨[], [("share", [.nat, .nat], .nat), ("owes", [.nat, .nat, .nat], .nat)], true⟩
noncomputable def js : JProg := (ToJS.toJS cfg owes.small.prog).getD []
theorem js_eq : ToJS.toJS cfg owes.small.prog = some js := by rfl

instance : JHost := ⟨fun _ _ _ => none⟩
theorem ts_written : Written [] js ts ("rt" :: globals ++ ["share", "owes"]) where
  rt := rfl
  free := by decide
  plain := by decide
  hosts := nofun
  fns {f fn} hf := by
    refine ⟨[], fun _ => none, [], ?_⟩
    have : (f, fn) ∈ js := by
      obtain ⟨a, b, h, _⟩ := List.lookup_eq_some_iff.1 hf; rw [h]; simp
    have hjs : js = [js[0]'(by decide), js[1]'(by decide)] := by rfl
    rw [hjs] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h <;> cases h <;> exact ⟨by decide, by rfl, by decide, by rfl, by rfl, by rfl⟩

theorem share_ts (total people : Nat) : Calls ts "share" [.big total, .big people] (.big (share total people)) := by
  letI : Oracle := ⟨fun _ _ => none⟩
  obtain ⟨_, _, r, s, h⟩ := core_to_ts (ToJS.HostOK.none _) js_eq ts_written (f := "share") rfl rfl
    (.cons .nat (.cons .nat .nil)) (.cons .big (.cons .big .nil)) (owes.small.share _ total people)
  cases r; cases s; exact h
theorem owes_ts (total people i : Nat) : Calls ts "owes" [.big total, .big people, .big i] (.big (owes total people i)) := by
  letI : Oracle := ⟨fun _ _ => none⟩
  obtain ⟨_, _, r, s, h⟩ := core_to_ts (ToJS.HostOK.none _) js_eq ts_written (f := "owes") rfl rfl
    (.cons .nat (.cons .nat (.cons .nat .nil))) (.cons .big (.cons .big (.cons .big .nil))) (owes.small.owes _ total people i)
  cases r; cases s; exact h

/-- info: 'Small.Custody.owes_ts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owes_ts

end Small.Custody
