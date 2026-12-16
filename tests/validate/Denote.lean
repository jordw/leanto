import Leanto.Denote
import Fixtures.Deep
/-!
The kernel check `gen --validate` runs per function (Leanto/Validate.lean,
`denotedOf`): `FnOk G params ret body sem`, proved by one unfolding of the
printed `f_ir` and `kernel_rfl`. `sumList_ir` is `leanto dump-ir --lean
Fixtures.Deep`'s transcription of `Fixtures.Deep.sumList`; its plain IR (`body
.nat_add`) is accepted, the same IR with `nat_sub` in place of `nat_add` is
rejected by the kernel. Run by tests/validate/run.sh.
-/
open Leanto.IR Leanto.Denote

set_option linter.unusedVariables false
def Fixtures.Deep.sumList_ir (x : (_root_.List _root_.Nat)) : _root_.Nat :=
  (match x with | [] => (0) | (head :: tail) => ((head + (Fixtures.Deep.sumList_ir (tail)))))

def U : Univ := ⟨fun _ => none, []⟩

def G : Fns U := fun n =>
  if n = `Fixtures.Deep.sumList then some ⟨[.list .nat], .nat, fun x => Fixtures.Deep.sumList_ir x.1⟩
  else none

def body (op : Prim) : List Stmt := [.match_ (.var "x") (.list .nat)
  [.mk "nil" [] [.return_ (.lit (.nat 0))],
   .mk "cons" [("tail", "tail"), ("head", "head")]
     [.return_ (.prim op [.var "head", .call `Fixtures.Deep.sumList [.var "tail"]])]] none]

theorem good : FnOk G [("x", .list .nat)] .nat (body .nat_add)
    ⟨[.list .nat], .nat, fun x => Fixtures.Deep.sumList_ir x.1⟩ := by
  refine ⟨_, rfl, ?_⟩; intro x; exact (Fixtures.Deep.sumList_ir.eq_def x.1).trans (by kernel_rfl)

-- Quot.sound: the denotation names the fixed-width operations (`FW.ops`:
-- `Int8.ofInt` and the rest, whose `BitVec` values carry proofs that use it);
-- Classical.choice: it names `Float.ofScientific` (`denFC`), whose model's
-- proofs use `Classical.propDecidable` (Lean's `Nat.pow_eq_zero`)
/-- info: 'good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms good

/-- error: (kernel) application type mismatch -/
#guard_msgs (substring := true) in
theorem bad : FnOk G [("x", .list .nat)] .nat (body .nat_sub)
    ⟨[.list .nat], .nat, fun x => Fixtures.Deep.sumList_ir x.1⟩ := by
  refine ⟨_, rfl, ?_⟩; intro x; exact (Fixtures.Deep.sumList_ir.eq_def x.1).trans (by kernel_rfl)
