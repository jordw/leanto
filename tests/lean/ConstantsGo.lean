import Leanto.Backend.Go.GoText
/-! The constants of a generated Go file are read as an enum's only if they are written as gen writes them: anything else is code
that nothing is proved of. -/
open Leanto.Backend.Go
def isRead (ls : List String) : Bool := match parts ("\n".intercalate (["const ("] ++ ls ++ [")"])) with | [.names ns] => ns == ["RedA", "RedB"] | _ => false
#guard isRead ["\tRedA Red = iota", "\tRedB"]
#guard [["\tRedA Red = iota", "xRedB"], ["xRedA Red = iota", "\tRedB"], ["\tRedA Red;X = iota", "\tRedB"], ["\tRedA,X Red = iota", "\tRedB"], ["\tRedA  = iota", "\tRedB"],
  ["\tRedA Red = iota", "\tRedB = 7"], ["\tRedA f() = iota", "\tRedB"], ["\tRedA Red = iota + 1", "\tRedB"]].all (!isRead ·)
