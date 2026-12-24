import Leanto.Backend.TypeScript.TSPrint
import Leanto.Backend.TypeScript.FileProof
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
/-- The generated file's functions, … -/
def own : List Func := written_functions
def file : File := .mk own ["shareCore", "share", "owesCore", "owes"] []
/-- … with rt.ts. -/
def ts : Leanto.Backend.TypeScript.Module := file.at fun _ _ => none

def sigs : ToJS.Sigs := [("share", [.nat, .nat], .nat), ("owes", [.nat, .nat, .nat], .nat)]
elab "sig_tree" : term => return toExpr (Names.Tree.ofList sigs)
def cfg : ToJS.Cfg := { D := [], S := sigs, sigT := sig_tree, tyT := .leaf }
/-- `share` checks its arguments, and calls `shareCore`. -/
def names := [("share", "shareCore"), ("owes", "owesCore")]
theorem written : Linked cfg owes.small.prog file names :=
  .mk (by rfl) (written_upTo (k := 2) (by rfl) written_nil) .nil

/-- No type of theirs needs a check of its own: rt.ts has those of numbers. -/
theorem checks : checkersOK cfg.D [] file = true := by rfl
theorem held {n : Nat} {u : Val} (h : Held cfg.D .nat (.nat n) u) : u = .big n := by
  obtain ⟨_, r, s⟩ := h; cases r; cases s; rfl
theorem share_ts (total people : Nat) : Calls ts "share" [.big total, .big people] (.big (share total people)) := by
  letI : Oracle := ⟨fun _ _ => none⟩
  obtain ⟨_, h, c⟩ := wrapped_ok (w := "share") (by rfl) (by rfl) checks
    (text_ok (C := cfg) trivial (HostFns.none _ _) (by rfl) written (f := "share") (n := "shareCore") (vs := [.nat total, .nat people]) rfl (by rfl) rfl rfl (owes.small.share _ total people)) (by rfl)
    _ ⟨_, .cons .nat (.cons .nat .nil), .cons .big (.cons .big .nil)⟩
  cases held h; exact c
theorem owes_ts (total people i : Nat) : Calls ts "owes" [.big total, .big people, .big i] (.big (owes total people i)) := by
  letI : Oracle := ⟨fun _ _ => none⟩
  obtain ⟨_, h, c⟩ := wrapped_ok (w := "owes") (by rfl) (by rfl) checks
    (text_ok (C := cfg) trivial (HostFns.none _ _) (by rfl) written (f := "owes") (n := "owesCore") (vs := [.nat total, .nat people, .nat i]) rfl (by rfl) rfl rfl (owes.small.owes _ total people i)) (by rfl)
    _ ⟨_, .cons .nat (.cons .nat (.cons .nat .nil)), .cons .big (.cons .big (.cons .big .nil))⟩
  cases held h; exact c

/-- info: 'Small.Custody.owes_ts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owes_ts

end Small.Custody
