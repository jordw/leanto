import Leanto

namespace Probe.Names

/-- A JSON-like value whose constructors are named like JDK types. -/
@[leanto] inductive JVal where
  | string (s : String)
  | list (xs : List JVal)
  | integer (cs : List Char)
  deriving Inhabited

@[leanto] def jsize : JVal → Nat
  | .string s => s.length
  | .list xs => xs.length
  | .integer cs => cs.length

@[leanto] def mkStr (s : String) : JVal := .string s

#eval jsize (mkStr "héllo")

end Probe.Names
