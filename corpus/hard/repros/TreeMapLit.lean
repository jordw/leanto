import Leanto
import Std.Data.TreeMap

/-! Repro: a TreeMap built from a literal list, with a lookup over it. -/

namespace TreeMapLit
open Std

def brackets : TreeMap Nat Nat :=
  TreeMap.ofList ([(500, 350), (1000, 480)] : List (Nat × Nat))

@[leanto] def baseFor (grams : Nat) : Option Nat := brackets.get? grams

end TreeMapLit
