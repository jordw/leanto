import Leanto
/-! A type of the user's called as Java's `List` (tests/genout/own-list.sh). -/
namespace Fixtures.OwnList

@[leanto] structure List where
  name : String
  items : _root_.List String
@[leanto] def names (xs : _root_.List List) : _root_.List String := xs.map (·.name)
@[leanto] def firsts (x : List) (ns : _root_.List Nat) : List × _root_.List Nat := ({ x with name := x.name ++ "!" }, ns.reverse)

end Fixtures.OwnList
