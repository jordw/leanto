import Leanto
/-! A module whose name has a letter beyond ASCII. -/
namespace Machine.Straße
@[leanto] def length (n : Nat) : Nat := n + 1
end Machine.Straße
