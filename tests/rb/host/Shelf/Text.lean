import Leanto
-- Host strings in other encodings (finding #9 of audit/rb/REPORT.md)
namespace Shelf.Text

@[leanto] def eq (a b : String) : Bool := a == b
@[leanto] def len (s : String) : Nat := s.length
@[leanto] def drop (s : String) (n : Nat) : String := s.drop n |>.toString
@[leanto] def push (s : String) (c : Char) : String := s.push c

end Shelf.Text
