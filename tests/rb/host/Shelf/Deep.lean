import Leanto
-- Deep values and JSON (finding #6 of audit/rb/REPORT.md): too deep for
-- Ruby's stack is a DecodeError or an EncodeError, never SystemStackError
namespace Shelf.Deep

@[leanto] inductive Ev where
  | leaf (n : Nat)
  | batch (evs : List Ev)
  deriving Leanto.EncodeJson

def nest : Nat → Ev
  | 0 => .leaf 7
  | k + 1 => .batch [nest k]

@[leanto] def mk (k : Nat) : Ev := nest k

/-- `{"tag":"batch","evs":[` `k` times around a leaf. -/
def nested (k : Nat) : String := Leanto.EncodeJson.encodeJson (nest k)

end Shelf.Deep
