import Leanto
/-! A module whose class is named `String`. -/
namespace Probe.String
@[leanto] def greet (xs : List String) : String := ", ".intercalate xs
@[leanto] def bang (s : String) : String := s.push '!'
end Probe.String
