import tests.fixtures.machine.same.First
/-! A function with the name of another of the same model. -/
namespace Machine.Second
@[leanto] def report (n : Nat) : Nat := Machine.First.report n * 2
end Machine.Second
