import Leanto.Core.Kernel
/-! `Kernel.badAxiom` finds a bad axiom each time it is asked with one record: of another theorem that rests on it, of the same one,
and of what it met on the way there; and it still answers about types, whose constructors name them. -/
open Lean Leanto.Core
namespace AxiomAuditAgain
axiom lie : 1 = 2
theorem one : 1 = 2 := lie
theorem two : 1 = 2 ∧ True := ⟨one, trivial⟩
inductive Tree where | leaf | node (l r : Tree)
theorem good (t : Tree) : t = t := rfl

run_cmd Elab.Command.liftCoreM do
  let seen ← IO.mkRef {}
  for (n, bad) in [(``good, false), (``two, true), (``one, true), (``two, true), (``lie, true), (``Tree.rec, false), (``good, false), (``one, true)] do
    unless (← Kernel.badAxiom seen n).isSome == bad do throwError "{n}: the audit says otherwise after others"
end AxiomAuditAgain
