import Leanto

/-! A module whose Java class is named `String`: inside it `java.lang.String`
must be written qualified (`String.join`, `toJson()`'s type). -/

namespace Fixtures.JavaNames.String

@[leanto] structure Greeting where
  text : String
  names : List String

@[leanto] def greet (g : Greeting) : String := g.text ++ ", ".intercalate g.names

@[leanto] def bang (s : String) : String := s.push '!'

/-- Functions named like JDK and runtime types. -/
@[leanto] def Rt (n : Nat) : Nat := n + 1
@[leanto] def Codecs (n : Nat) : Nat := Rt n + 1
@[leanto] def List (n : Nat) : Nat := Codecs n + 1

end Fixtures.JavaNames.String
