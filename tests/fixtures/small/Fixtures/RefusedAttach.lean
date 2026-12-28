import Leanto
/-! `xs.attach` has values whose type depends on `xs`: refused, with what to write. -/
namespace Small.Fixtures.RefusedAttach
@[leanto] def total (xs : List Nat) : Nat := xs.attach.foldl (fun a x => a + x.val) 0
end Small.Fixtures.RefusedAttach
