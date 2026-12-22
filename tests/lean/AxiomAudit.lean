import Leanto.Core.Kernel
/-! `Kernel.badAxiom`, the audit of every theorem a gen adds, refuses what Lean's own `collectAxioms`
shows to rest on more than Lean's three axioms, and nothing else; also after it has seen others. -/
open Lean Leanto.Core
namespace AxiomAudit
axiom lie : 1 = 2
theorem direct : 1 = 2 := lie
theorem through : 1 = 2 ∧ True := ⟨direct, trivial⟩
theorem classical (p : Prop) : p ∨ ¬p := Classical.em p
theorem plain : 2 + 2 = 4 := rfl
set_option warn.sorry false in
theorem hole : 3 = 4 := by sorry
theorem native : 10 < 20 := by native_decide

run_cmd Elab.Command.liftCoreM do
  let shared ← IO.mkRef {}
  for (n, bad) in [(``classical, false), (``plain, false), (``List.map_map, false), (``through, true), (``hole, true), (``native, true)] do
    let lean := (← collectAxioms n).any (![``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless lean == bad do throwError "{n}: the test expects {bad}, and Lean says {lean}"
    for seen in [← IO.mkRef {}, shared] do
      unless (← Kernel.badAxiom seen n).isSome == bad do throwError "{n}: the audit differs from Lean's"
end AxiomAudit
