import Leanto.Backend.Go.GoSyntax
/-! The constants of a generated Go file are an enum's, written in one way; a name of one that holds code keeps the file from being written. -/
open Leanto.Backend.Go
def enum (t : String) (cs : List String) : GoFile := { items := [.enum [] t cs] }
#guard (enum "Red" ["RedA", "RedB"]).odd.isEmpty
#guard (Ast.Item.enum [] "Red" ["RedA", "RedB"]).lines == ["type Red uint8", "", "const (", "\tRedA Red = iota", "\tRedB", ")"]
#guard [["RedA", "RedB = 7"], ["RedA Red;X", "RedB"], ["RedA,X", "RedB"], ["RedA f()", "RedB"], ["RedA", ""], ["RedA", "_"], ["RedA", "RedB\n\tRedC"], ["RedA", "Réd"],
  ["RedA", "func"], []].all fun cs => !(enum "Red" cs).odd.isEmpty
#guard ["", "Red uint8 = 1; var X", "type"].all fun t => !(enum t ["RedA", "RedB"]).odd.isEmpty
